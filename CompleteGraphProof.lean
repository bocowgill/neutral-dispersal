/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import MoranModel

/-!
# Strict fixation inequalities against complete dispersal
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal

/-! ## Base -/

section

open scoped ENNReal NNReal

noncomputable section
namespace Neutral
open scoped Classical
variable {n : ℕ}
abbrev Site (n : ℕ) := Fin n
abbrev State (n : ℕ) := Finset (Fin n)
abbrev Graph (n : ℕ) := SimpleGraph (Fin n)

def nbr (G : Graph n) (i : Fin n) : State n :=
  Finset.univ.filter fun j ↦ G.Adj i j

def p (G : Graph n) (i j : Fin n) : ℝ :=
  if G.Adj i j then 1 / ((nbr G i).card : ℝ) else 0

def fix (A B : Graph n) (S : State n) : ℝ :=
  (MoranProcess.fixationProbability B A 1 S).toReal

def gen (A B : Graph n) (f : State n → ℝ) (S : State n) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ Sᶜ,
    (p A i j * (f (insert j S) - f S) + p B j i * (f (S.erase i) - f S))

end Neutral
end

end

/-! ## Cuts -/

section

noncomputable section
namespace Neutral
open scoped Classical
variable {n : ℕ}

/-- The total weight of replacement attempts inside S. -/
def internal (G : Graph n) (S : State n) : ℝ := ∑ i ∈ S, ∑ j ∈ S, p G i j

theorem p_row (hn : 2 ≤ n) {G : Graph n} (hG : G.Connected) (i : Fin n) :
    (∑ j, p G i j) = 1 := by
  let : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨j, hj⟩ := hG.preconnected.exists_adj_of_nontrivial i
  have hpos : 0 < (nbr G i).card :=
    Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  simp only [p, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_one_div_cancel (Nat.cast_ne_zero.mpr hpos.ne')

theorem p_top (hn : 2 ≤ n) {i j : Fin n} (h : i ≠ j) :
    p (⊤ : Graph n) i j = 1 / ((n : ℝ) - 1) := by
  have hn' : 1 ≤ n := by omega
  simp [p, h, nbr, Finset.filter_ne, Finset.card_erase_of_mem, Nat.cast_sub hn']

theorem cut_birth (hn : 2 ≤ n) {G : Graph n} (hG : G.Connected) (S : State n) :
    (∑ i ∈ S, ∑ j ∈ Sᶜ, p G i j) = (S.card : ℝ) - internal G S := by
  rw [eq_sub_iff_add_eq, internal, ← Finset.sum_add_distrib]
  simp [Finset.sum_compl_add_sum, p_row hn hG]

theorem cut_death (hn : 2 ≤ n) (S : State n) :
    (∑ i ∈ S, ∑ j ∈ Sᶜ, p (⊤ : Graph n) j i) =
      (S.card : ℝ) * ((n : ℝ) - S.card) / ((n : ℝ) - 1) := by
  have hs : S.card ≤ n := by simpa using S.card_le_univ
  have hji : ∀ i ∈ S, ∀ j ∈ Sᶜ, j ≠ i := fun i hi j hj he ↦
    Finset.mem_compl.mp hj (he.symm ▸ hi)
  have hw : (∑ i ∈ S, ∑ j ∈ Sᶜ, p (⊤ : Graph n) j i) =
      ∑ _i ∈ S, ∑ _j ∈ Sᶜ, 1 / ((n : ℝ) - 1) :=
    Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ p_top hn (hji i hi j hj)
  simp [hw, Finset.card_compl, Nat.cast_sub hs, div_eq_mul_inv, mul_assoc]

theorem internal_top (hn : 2 ≤ n) (S : State n) :
    internal (⊤ : Graph n) S = (S.card : ℝ) * ((S.card : ℝ) - 1) / ((n : ℝ) - 1) := by
  let : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have hb := cut_birth (G := (⊤ : Graph n)) hn SimpleGraph.connected_top S
  have hsymm (i j : Fin n) : p (⊤ : Graph n) i j = p (⊤ : Graph n) j i :=
    if h : i = j then by rw [h] else (p_top hn h).trans (p_top hn (Ne.symm h)).symm
  have hc : (S.card : ℝ) - internal (⊤ : Graph n) S =
      (S.card : ℝ) * ((n : ℝ) - S.card) / ((n : ℝ) - 1) :=
    hb.symm.trans ((Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ hsymm i j).trans (cut_death hn S))
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  field_simp at hc ⊢
  linarith only [hc]

theorem exists_zero_pair {G : Graph n} (hne : G ≠ ⊤) :
    ∃ S : State n, S.card = 2 ∧ internal G S = 0 := by
  obtain ⟨a, b, hab, h⟩ := SimpleGraph.ne_top_iff_exists_not_adj.mp hne
  have h' : ¬G.Adj b a := fun e ↦ h e.symm
  exact ⟨{a, b}, by simp [hab], by simp [internal, p, hab, h, h']⟩

end Neutral
end

end

/-! ## RealStep -/

section

open scoped ENNReal NNReal
open Filter Topology MoranProcess

noncomputable section
namespace Neutral
open scoped Classical
variable {n : ℕ}

private lemma fix_neighbors_nonempty (hn : 2 ≤ n) {A B : Graph n}
    (ha : A.Connected) (hb : B.Connected) (S : State n) (i : Fin n) :
    nbr (if i ∈ S then A else B) i ≠ ∅ := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have h : (if i ∈ S then A else B).Connected := by split <;> assumption
  obtain ⟨j, hj⟩ := h.preconnected.exists_adj_of_nontrivial i
  exact (show (nbr (if i ∈ S then A else B) i).Nonempty from
    ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩).ne_empty

private lemma fix_finite_step (hn : 2 ≤ n) {A B : Graph n}
    (ha : A.Connected) (hb : B.Connected) (S : State n)
    (h₀ : S ≠ ∅) (h₁ : S ≠ Finset.univ) (t : ℕ) :
    fixationProbabilityWithin B A 1 (t + 1) S =
      (∑ v : Fin n, (∑ w ∈ nbr (if v ∈ S then A else B) v,
        fixationProbabilityWithin B A 1 t (if v ∈ S then insert w S else S.erase w)) /
          ((nbr (if v ∈ S then A else B) v).card : ℝ≥0∞)) / (n : ℝ≥0∞) := by
  have hh := fix_neighbors_nonempty hn ha hb S
  unfold nbr at hh
  simp only [fixationProbabilityWithin, ite_eq_right h₀, ite_eq_right h₁, ENNReal.coe_one, ite_self,
    one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    nbr, hh, ite_false]

private lemma fix_mono_step (hn : 2 ≤ n) {A B : Graph n}
    (ha : A.Connected) (hb : B.Connected) (S : State n) (t : ℕ) :
    fixationProbabilityWithin B A 1 t S ≤ fixationProbabilityWithin B A 1 (t + 1) S := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  induction t generalizing S with
  | zero =>
    by_cases hs : S = Finset.univ
    · simp [hs]
    · rw [fixationProbabilityWithin, ite_eq_right hs]
      exact zero_le
  | succ t ih =>
    by_cases h₁ : S = Finset.univ
    · simp [h₁]
    by_cases h₀ : S = ∅
    · simp [h₀]
    rw [fix_finite_step hn ha hb S h₀ h₁ (t + 1), fix_finite_step hn ha hb S h₀ h₁ t]
    exact ENNReal.div_le_div_right
      (Finset.sum_le_sum fun _ _ ↦ ENNReal.div_le_div_right
        (Finset.sum_le_sum fun _ _ ↦ ih _) _) _

private lemma fix_ENNReal_step (hn : 2 ≤ n) {A B : Graph n}
    (ha : A.Connected) (hb : B.Connected) (S : State n)
    (h₀ : S ≠ ∅) (h₁ : S ≠ Finset.univ) :
    fixationProbability B A 1 S =
      (∑ v : Fin n, (∑ w ∈ nbr (if v ∈ S then A else B) v,
        fixationProbability B A 1 (if v ∈ S then insert w S else S.erase w)) /
          ((nbr (if v ∈ S then A else B) v).card : ℝ≥0∞)) / (n : ℝ≥0∞) := by
  have hlim (T : State n) :
      Tendsto (fun t ↦ fixationProbabilityWithin B A 1 t T) atTop
        (𝓝 (fixationProbability B A 1 T)) :=
    tendsto_atTop_iSup (monotone_nat_of_le_succ (fix_mono_step hn ha hb T))
  have ht := (hlim S).comp (tendsto_add_atTop_nat 1)
  simp only [Function.comp_def, fix_finite_step hn ha hb S h₀ h₁] at ht
  refine tendsto_nhds_unique ht (ENNReal.Tendsto.div_const
    (tendsto_finsetSum _ fun v _ ↦ ENNReal.Tendsto.div_const
      (tendsto_finsetSum _ fun w _ ↦ hlim _) (Or.inr ?_)) (Or.inr ?_))
  · exact_mod_cast Finset.card_ne_zero.mpr
      (Finset.nonempty_iff_ne_empty.mpr (fix_neighbors_nonempty hn ha hb S v))
  · exact_mod_cast (show n ≠ 0 by omega)

theorem fix_real_step (hn : 2 ≤ n) {A B : Graph n}
    (ha : A.Connected) (hb : B.Connected) (S : State n)
    (h₀ : S ≠ ∅) (h₁ : S ≠ Finset.univ) :
    fix A B S =
      (∑ v : Fin n, (∑ w ∈ nbr (if v ∈ S then A else B) v,
        fix A B (if v ∈ S then insert w S else S.erase w)) /
          ((nbr (if v ∈ S then A else B) v).card : ℝ)) / (n : ℝ) := by
  have hfinite (T : State n) : fixationProbability B A 1 T ≠ ∞ :=
    ((fixationProbability_le_one B A 1 T).trans_lt ENNReal.one_lt_top).ne
  unfold fix
  rw [fix_ENNReal_step hn ha hb S h₀ h₁, ENNReal.toReal_div, ENNReal.toReal_sum]
  · simp only [ENNReal.toReal_div, ENNReal.toReal_natCast,
      ENNReal.toReal_sum (fun _ _ ↦ hfinite _)]
  · intro v _
    refine ENNReal.div_ne_top (ENNReal.sum_ne_top.mpr fun _ _ ↦ hfinite _) ?_
    exact_mod_cast Finset.card_ne_zero.mpr
      (Finset.nonempty_iff_ne_empty.mpr (fix_neighbors_nonempty hn ha hb S v))

end Neutral
end

end

/-! ## Harmonic -/

section

noncomputable section
namespace Neutral
open scoped Classical
variable {n : ℕ}

theorem fix_empty (hn : 2 ≤ n) (A B : Graph n) : fix A B ∅ = 0 := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  simp [fix]

theorem fix_full (A B : Graph n) : fix A B Finset.univ = 1 := by
  simp [fix]

private lemma nbr_drift {G : Graph n} (hn : 2 ≤ n) (hc : G.Connected) (i : Fin n)
    (F : Fin n → ℝ) (x : ℝ) :
    ∑ j, p G i j * (F j - x) =
      (∑ j ∈ nbr G i, F j) / ((nbr G i).card : ℝ) - x := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨j, hj⟩ := hc.preconnected.exists_adj_of_nontrivial i
  have hpos : 0 < ((nbr G i).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (show (nbr G i).Nonempty from
      ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩)
  simp only [p, ite_mul, zero_mul, ← Finset.sum_filter, ← Finset.mul_sum,
    Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  unfold nbr at hpos ⊢
  field_simp

/-- The two terms in the generator sum contributions of reproduction by
different types. Parents replacing their own type have zero contribution. -/
theorem gen_avg {A B : Graph n} (hn : 2 ≤ n) (ha : A.Connected)
    (hb : B.Connected) (f : State n → ℝ) (S : State n) :
    gen A B f S = ∑ i : Fin n,
      ((∑ j ∈ nbr (if i ∈ S then A else B) i, f (if i ∈ S then insert j S else S.erase j))
      / ((nbr (if i ∈ S then A else B) i).card : ℝ) - f S) := by
  simp only [gen, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j ↦ p B j i * (f (S.erase i) - f S)),
    ← Finset.sum_add_sum_compl S]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i hi ↦ ?_)
    (Finset.sum_congr rfl fun i hi ↦ ?_)
  · simp only [ite_eq_left hi]
    refine (Finset.sum_subset (Finset.subset_univ _) ?_).trans
      (nbr_drift hn ha i (fun j ↦ f (insert j S)) (f S))
    exact fun x _ hx ↦ by simp [Finset.notMem_compl.mp hx]
  · simp only [ite_eq_right (Finset.mem_compl.mp hi)]
    refine (Finset.sum_subset (Finset.subset_univ _) ?_).trans
      (nbr_drift hn hb i (fun j ↦ f (S.erase j)) (f S))
    exact fun x _ hx ↦ by simp [hx]

/-- The eventual fixation probability is harmonic for the neutral generator. -/
theorem fix_harmonic (hn : 2 ≤ n) {A B : Graph n} (ha : A.Connected)
    (hb : B.Connected) (S : State n) : gen A B (fix A B) S = 0 := by
  by_cases h₀ : S = ∅
  · simp [gen, h₀]
  by_cases h₁ : S = Finset.univ
  · simp [gen, h₁]
  have h := fix_real_step hn ha hb S h₀ h₁
  rw [gen_avg hn ha hb, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, sub_eq_zero]
  exact ((eq_div_iff (by exact_mod_cast (show n ≠ 0 by omega))).mp h).symm.trans (mul_comm _ _)

lemma death_edge {B : Graph n} (hb : B.Connected) {S : State n}
    (h₀ : S ≠ ∅) (h₁ : S ≠ Finset.univ) : ∃ i ∈ S, ∃ j ∈ Sᶜ, B.Adj j i := by
  by_contra! h
  obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr h₀
  apply h₁
  refine Finset.eq_univ_of_forall fun j ↦ ?_
  have hr := (SimpleGraph.reachable_iff_reflTransGen _ _).mp (hb.preconnected i j)
  induction hr with
  | refl => exact hi
  | tail _ ha ih =>
    exact Classical.byContradiction fun hj ↦ h _ ih _ (Finset.mem_compl.mpr hj) ha.symm

end Neutral
end

end

/-! ## Swap -/

section

noncomputable section
namespace Neutral

theorem gen_swap_add {n : ℕ} (A B : Graph n) (f g : State n → ℝ) (S : State n) :
    gen A B (fun T ↦ f T + g Tᶜ) S = gen A B f S + gen B A g Sᶜ := by
  simp only [gen, compl_compl, Finset.compl_insert, Finset.compl_erase]
  rw [Finset.sum_comm (s := Sᶜ) (t := S)]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

theorem gen_neg {n : ℕ} (A B : Graph n) (f : State n → ℝ) (S : State n) :
    gen A B (fun T ↦ -f T) S = -gen A B f S := by
  simp only [gen, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

end Neutral
end

end

/-! ## Complement -/

section

noncomputable section
namespace Neutral
open scoped Classical
variable {n : ℕ}

/-- The maximum principle follows by tracing a maximizing state of smallest
size. A cut edge of the resident graph allows the loss of one mutant. -/
theorem subharmonic_le {A B : Graph n} (hb : B.Connected) {f : State n → ℝ}
    (hf : ∀ S, 0 ≤ gen A B f S) {c : ℝ} (h₀ : f ∅ ≤ c) (h₁ : f Finset.univ ≤ c)
    (T : State n) : f T ≤ c := by
  obtain ⟨U, _, hu⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  let M := Finset.univ.filter fun R : State n ↦ f R = f U
  have hu' : U ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  obtain ⟨S, hs, hmin⟩ := Finset.exists_min_image M Finset.card ⟨U, hu'⟩
  have he : f S = f U := (Finset.mem_filter.mp hs).2
  have hmax (R) : f R ≤ f S := (hu R (Finset.mem_univ _)).trans_eq he.symm
  refine (hmax T).trans ?_
  by_cases hs₀ : S = ∅
  · exact hs₀.symm ▸ h₀
  by_cases hs₁ : S = Finset.univ
  · exact hs₁.symm ▸ h₁
  obtain ⟨i, hi, j, hj, hji⟩ := death_edge hb hs₀ hs₁
  have hstrict : f (S.erase i) < f S := by
    refine lt_of_le_of_ne (hmax _) fun heq ↦ ?_
    exact (Finset.card_erase_lt_of_mem hi).not_ge
      (hmin _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.trans he⟩))
  have hp (G : Graph n) (a b : Fin n) : 0 ≤ p G a b := by
    unfold p
    split <;> positivity
  have hpb : 0 < p B j i := by
    have hpos : 0 < ((nbr B j).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr (show (nbr B j).Nonempty from
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji⟩⟩)
    simpa only [p, ite_eq_left hji] using one_div_pos.mpr hpos
  have hnp (a b) :
      p A a b * (f (insert b S) - f S) + p B b a * (f (S.erase a) - f S) ≤ 0 :=
    add_nonpos (mul_nonpos_of_nonneg_of_nonpos (hp _ _ _) (sub_nonpos.mpr (hmax _)))
      (mul_nonpos_of_nonneg_of_nonpos (hp _ _ _) (sub_nonpos.mpr (hmax _)))
  refine False.elim ((hf S).not_gt ?_)
  unfold gen
  refine Finset.sum_neg' (fun a _ ↦ Finset.sum_nonpos fun b _ ↦ hnp a b)
    ⟨i, hi, Finset.sum_neg' (fun b _ ↦ hnp i b) ⟨j, hj, ?_⟩⟩
  exact add_neg_of_nonpos_of_neg
    (mul_nonpos_of_nonneg_of_nonpos (hp _ _ _) (sub_nonpos.mpr (hmax _)))
    (mul_neg_of_pos_of_neg hpb (sub_neg.mpr hstrict))

theorem harmonic_le {A B : Graph n} (hb : B.Connected) {f : State n → ℝ}
    (hf : ∀ S, gen A B f S = 0) {c : ℝ} (h₀ : f ∅ ≤ c) (h₁ : f Finset.univ ≤ c)
    (T : State n) : f T ≤ c :=
  subharmonic_le hb (fun S ↦ (hf S).ge) h₀ h₁ T

/-- Exchanging the two types interchanges fixation and extinction. -/
theorem fix_compl (hn : 2 ≤ n) {A B : Graph n} (ha : A.Connected)
    (hb : B.Connected) (S : State n) : fix A B S + fix B A Sᶜ = 1 := by
  let F := fun T : State n ↦ fix A B T + fix B A Tᶜ
  have h₀ : F ∅ = 1 := by simp [F, fix_empty hn, fix_full]
  have h₁ : F Finset.univ = 1 := by simp [F, fix_empty hn, fix_full]
  have hh (T) : gen A B F T = 0 := by
    simp only [F, gen_swap_add, fix_harmonic hn ha hb, fix_harmonic hn hb ha, add_zero]
  have hh' (T) : gen A B (fun R ↦ -F R) T = 0 := by rw [gen_neg, hh, neg_zero]
  refine le_antisymm (harmonic_le hb hh h₀.le h₁.le S) ?_
  exact neg_le_neg_iff.mp
    (harmonic_le hb hh' (neg_le_neg h₀.ge) (neg_le_neg h₁.ge) S)

end Neutral
end

end

/-! ## FixPos -/

section

noncomputable section
namespace Neutral
open scoped Classical
variable {n : ℕ}

/-- Every nonempty mutant set has positive fixation probability. A connected
mutant graph allows one more mutant to be added at every proper set. -/
theorem fix_pos (hn : 2 ≤ n) {A B : Graph n} (ha : A.Connected) (hb : B.Connected)
    {S : State n} (hS : S.Nonempty) : 0 < fix A B S := by
  refine Finset.strongDownwardInductionOn (p := fun T : State n ↦ T.Nonempty → 0 < fix A B T)
    S ?_ S.card_le_univ hS
  intro T ih _ hT
  by_cases hU : T = Finset.univ
  · simp [hU, fix_full]
  obtain ⟨i, hi, j, hj, hji⟩ := death_edge ha hT.ne_empty hU
  have hnext : 0 < fix A B (insert j T) :=
    ih (Finset.card_le_univ _) (Finset.ssubset_insert (Finset.mem_compl.mp hj))
      (Finset.insert_nonempty _ _)
  have hnn (R) : 0 ≤ fix A B R := ENNReal.toReal_nonneg
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [fix_real_step hn ha hb T hT.ne_empty hU]
  refine div_pos (Finset.sum_pos' (fun _ _ ↦ div_nonneg
    (Finset.sum_nonneg fun _ _ ↦ hnn _) (by positivity)) ⟨i, Finset.mem_univ i, ?_⟩) hn'
  have hj' : j ∈ nbr A i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji.symm⟩
  simp only [ite_eq_left hi]
  exact div_pos (Finset.sum_pos' (fun _ _ ↦ hnn _) ⟨j, hj', hnext⟩)
    (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨j, hj'⟩))

end Neutral
end

end

/-! ## GenCard -/

section

noncomputable section
namespace Neutral
open scoped Classical
variable {n : ℕ}

theorem gen_card (hn : 2 ≤ n) {G : Graph n} (hG : G.Connected) (S : State n) :
    gen G ⊤ (fun T ↦ (T.card : ℝ)) S = (S.card : ℝ) - internal G S -
      S.card * ((n : ℝ) - S.card) / ((n : ℝ) - 1) := by
  rw [← cut_birth hn hG, ← cut_death hn, gen, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hsize : 1 ≤ S.card := Finset.card_pos.mpr ⟨i, hi⟩
  simp [Finset.card_insert_of_notMem (Finset.mem_compl.mp hj), Finset.card_erase_of_mem hi,
    Nat.cast_sub hsize, sub_eq_add_neg]

theorem internal_full (hn : 2 ≤ n) {G : Graph n} (hG : G.Connected) :
    internal G Finset.univ = (n : ℝ) := by
  simp [internal, p_row hn hG]

end Neutral
end

end

/-! ## Adjoint -/

section

noncomputable section
namespace Neutral
open scoped Classical
variable {n : ℕ}

/-- Count a state and a site on either side of the same deletion. -/
private lemma sum_states_toggle (a : State n → Fin n → ℝ) :
    (∑ S : State n, ∑ i ∈ S, a S i) =
      ∑ S : State n, ∑ i ∈ Sᶜ, a (insert i S) i := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  apply Finset.sum_bij' (fun ⟨S, i⟩ _ ↦ ⟨S.erase i, i⟩)
    (fun ⟨S, i⟩ _ ↦ ⟨insert i S, i⟩)
  all_goals
    rintro ⟨S, i⟩ h
    have hi := (Finset.mem_sigma.mp h).2
    simp_all

private lemma birth_in (G : Graph n) (w : ℕ → ℝ) (F : State n → ℝ) :
    (∑ S : State n, w S.card * (∑ i ∈ S, ∑ j ∈ Sᶜ, p G i j * F (insert j S))) =
      ∑ S : State n, w (S.card - 1) * (∑ i ∈ S, ∑ j ∈ S, p G i j) * F S := by
  simp_rw [Finset.sum_comm (f := fun i j ↦ p G i j * F (insert j _)), Finset.mul_sum]
  refine Eq.trans (b := ∑ S : State n, (∑ j ∈ S, ∑ i ∈ S.erase j,
    w (S.erase j).card * (p G i j * F S))) ?_ ?_
  · rw [sum_states_toggle]
    exact Finset.sum_congr rfl fun S _ ↦ Finset.sum_congr rfl fun j hj ↦
      by rw [Finset.erase_insert (Finset.mem_compl.mp hj)]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Finset.sum_comm (s := S) (t := S), Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.card_erase_of_mem hj, Finset.sum_mul, ← Finset.add_sum_erase S _ hj]
  simp [p, mul_assoc]

private lemma death_in (G : Graph n) (w : ℕ → ℝ) (F : State n → ℝ) :
    (∑ S : State n, w S.card * (∑ i ∈ S, ∑ j ∈ Sᶜ, p G j i * F (S.erase i))) =
      ∑ S : State n, w (S.card + 1) * (∑ i ∈ Sᶜ, ∑ j ∈ Sᶜ, p G j i) * F S := by
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [sum_states_toggle]
  refine Finset.sum_congr rfl fun S _ ↦ Finset.sum_congr rfl fun i hi ↦ ?_
  have h' := Finset.mem_compl.mp hi
  rw [Finset.erase_insert h', Finset.card_insert_of_notMem h',
    ← Finset.add_sum_erase Sᶜ _ hi]
  have hc : (insert i S)ᶜ = Sᶜ.erase i := by ext j; simp
  simp [hc, p, mul_assoc]

private lemma gen_split {G : Graph n} (F : State n → ℝ) (S : State n) :
    gen G ⊤ F S =
      (∑ i ∈ S, ∑ j ∈ Sᶜ, p G i j * F (insert j S)) +
      (∑ i ∈ S, ∑ j ∈ Sᶜ, p (⊤ : Graph n) j i * F (S.erase i)) -
      ((∑ i ∈ S, ∑ j ∈ Sᶜ, p G i j) +
        ∑ i ∈ S, ∑ j ∈ Sᶜ, p (⊤ : Graph n) j i) * F S := by
  simp only [gen, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    add_mul, Finset.sum_mul]
  ring

/-- Summing the Moran generator against a weight depending only on the
number of mutants. Incoming updates count parents and children already
of the same type in the destination state. -/
theorem adjoint (hn : 2 ≤ n) {G : Graph n} (hG : G.Connected)
    (w : ℕ → ℝ) (F : State n → ℝ) :
    (∑ S : State n, w S.card * gen G ⊤ F S) =
      ∑ S : State n, ((w (S.card - 1) * internal G S +
        w (S.card + 1) * ((n : ℝ) - S.card) * ((n : ℝ) - S.card - 1) /
          ((n : ℝ) - 1) -
        w S.card * ((S.card : ℝ) - internal G S +
          S.card * ((n : ℝ) - S.card) / ((n : ℝ) - 1))) * F S) := by
  simp_rw [gen_split, cut_birth hn hG, cut_death hn]
  conv_lhs =>
    simp only [mul_sub (w _), mul_add (w _), Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [birth_in, death_in, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hs : S.card ≤ n := by simpa using Finset.card_le_univ S
  rw [Finset.sum_comm (s := Sᶜ) (t := Sᶜ), ← internal, ← internal,
    internal_top hn, Finset.card_compl, Fintype.card_fin, Nat.cast_sub hs]
  ring

end Neutral
end

end

/-! ## Boundary -/

section

open scoped ENNReal NNReal
noncomputable section
namespace Neutral
open scoped Classical

variable {n : ℕ}

lemma penultimate_layer (hn : 2 ≤ n) :
    Finset.univ.filter (fun S : State n ↦ S.card = n-1) =
      Finset.univ.image (fun i : Fin n ↦ ({i} : State n)ᶜ) := by
  ext S
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro hs
    have hsc : Sᶜ.card = 1 := by
      rw [Finset.card_compl, Fintype.card_fin]
      omega
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hsc
    exact ⟨i, by rw [← hi, compl_compl]⟩
  · rintro ⟨i, rfl⟩
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_singleton]

theorem boundary_sum (hn : 2 ≤ n) (z : State n → ℝ) :
    (∑ S : State n, if S.card = n then (n.factorial : ℝ) * n * z S
      else if S.card = n-1 then -(n.factorial : ℝ)*z S else 0) =
    (n.factorial : ℝ) * ((n : ℝ) * z Finset.univ - ∑ i : Fin n, z ({i} : State n)ᶜ) := by
  have split (S : State n) :
      (if S.card = n then (n.factorial : ℝ) * n * z S
      else if S.card = n-1 then -(n.factorial : ℝ)*z S else 0) =
      (if S = Finset.univ then (n.factorial : ℝ) * n * z S else 0) -
      (if S.card = n-1 then (n.factorial : ℝ)*z S else 0) := by
    have hall : S.card = n ↔ S = Finset.univ := by
      simpa using Finset.card_eq_iff_eq_univ S
    by_cases hs : S.card = n
    · simp [hall.mp hs, show n ≠ n-1 by omega]
    · rw [ite_eq_right hs, ite_eq_right (mt hall.mpr hs)]
      split <;> simp
  simp_rw [split]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _),
    ← Finset.sum_filter, penultimate_layer hn, Finset.sum_image]
  · rw [← Finset.mul_sum, mul_sub, mul_assoc]
  · exact (compl_injective.comp Finset.singleton_injective).injOn

theorem uniform_of_lt (hn : 2 ≤ n) (A B : Graph n)
    (h : (∑ i : Fin n, fix A B {i}) < 1) :
    MoranProcess.uniformFixationProbability B A 1 < 1 / (n : ℝ≥0∞) := by
  have hf (i : Fin n) (_ : i ∈ Finset.univ) :
      MoranProcess.fixationProbability B A 1 {i} ≠ ∞ :=
    (lt_of_le_of_lt (MoranProcess.fixationProbability_le_one B A 1 {i}) ENNReal.one_lt_top).ne
  rw [MoranProcess.uniformFixationProbability, Fintype.card_fin]
  apply ENNReal.div_lt_div_right (by exact_mod_cast (show n ≠ 0 by omega)) (by finiteness)
  rw [← ENNReal.toReal_lt_toReal (ENNReal.sum_ne_top.mpr hf) ENNReal.one_ne_top,
    ENNReal.toReal_sum hf, ENNReal.toReal_one]
  exact h

theorem uniform_of_gt (hn : 2 ≤ n) (A B : Graph n)
    (h : 1 < (∑ i : Fin n, fix A B {i})) :
    1 / (n : ℝ≥0∞) < MoranProcess.uniformFixationProbability B A 1 := by
  have hf (i : Fin n) (_ : i ∈ Finset.univ) :
      MoranProcess.fixationProbability B A 1 {i} ≠ ∞ :=
    (lt_of_le_of_lt (MoranProcess.fixationProbability_le_one B A 1 {i}) ENNReal.one_lt_top).ne
  rw [MoranProcess.uniformFixationProbability, Fintype.card_fin]
  apply ENNReal.div_lt_div_right (by exact_mod_cast (show n ≠ 0 by omega)) (by finiteness)
  rw [← ENNReal.toReal_lt_toReal ENNReal.one_ne_top (ENNReal.sum_ne_top.mpr hf),
    ENNReal.toReal_sum hf, ENNReal.toReal_one]
  exact h

end Neutral
end

end

/-! ## Tangent -/

section

namespace Neutral

private def surplus (n : ℕ) (x y : ℝ) : ℝ :=
  y^(n+1)+(n:ℝ)*x^(n+1)-((n:ℝ)+1)*x^n*y

private theorem surplus_succ (n : ℕ) (x y : ℝ) :
    surplus (n+1) x y = x * surplus n x y + (y-x)*(y^(n+1)-x^(n+1)) := by
  simp only [surplus, Nat.cast_add, Nat.cast_one, pow_succ]
  ring

private theorem gap_pos {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x ≠ y) (n : ℕ) :
    0 < (y-x)*(y^(n+1)-x^(n+1)) :=
  (lt_or_gt_of_ne hxy).elim
    (fun h => mul_pos (sub_pos.mpr h)
      (sub_pos.mpr (pow_lt_pow_left₀ h hx (Nat.succ_ne_zero n))))
    (fun h => mul_pos_of_neg_of_neg (sub_neg.mpr h)
      (sub_neg.mpr (pow_lt_pow_left₀ h hy (Nat.succ_ne_zero n))))

private theorem surplus_zero (x y : ℝ) : surplus 0 x y = 0 := by
  simp [surplus]

private theorem surplus_pos {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x ≠ y) (n : ℕ) :
    0 < surplus (n+1) x y :=
  Nat.rec (motive := fun k => 0 < surplus (k+1) x y)
    ((surplus_succ 0 x y).symm ▸
      add_pos_of_nonneg_of_pos (mul_nonneg hx (surplus_zero x y).ge) (gap_pos hx hy hxy 0))
    (fun k ih => (surplus_succ (k+1) x y).symm ▸
      add_pos_of_nonneg_of_pos (mul_nonneg hx ih.le) (gap_pos hx hy hxy (k+1))) n

private theorem surplus_self (n : ℕ) (x : ℝ) : surplus n x x = 0 := by
  simp only [surplus, pow_succ]
  ring

private theorem surplus_strict {n : ℕ} (hn : 2 ≤ n) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : x ≠ y) : 0 < surplus n x y :=
  (Nat.sub_add_cancel (Nat.le_trans (by decide : 1 ≤ 2) hn)) ▸
    surplus_pos hx hy hxy (n-1)

theorem tangent {n : ℕ} (hn : 2 ≤ n) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ y^(n+1)+(n:ℝ)*x^(n+1)-((n:ℝ)+1)*x^n*y :=
  (eq_or_ne x y).elim
    (fun h => h ▸ (surplus_self n y).ge)
    (fun h => (surplus_strict hn hx hy h).le)

theorem tangent_eq {n : ℕ} (hn : 2 ≤ n) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : y^(n+1)+(n:ℝ)*x^(n+1)-((n:ℝ)+1)*x^n*y = 0) : x = y :=
  Classical.byContradiction (fun hne => (surplus_strict hn hx hy hne).ne' h)

end Neutral

end

/-! ## TopDrift -/

section

noncomputable section
namespace Neutral
open scoped Classical
variable {n : ℕ}

def ratio (G : Graph n) (S : State n) : ℝ := (n : ℝ) * fix G ⊤ S / S.card

def phi (G : Graph n) (S : State n) : ℝ := (S.card : ℝ) * (ratio G S) ^ (n + 1)

def qty (G : Graph n) (S : State n) : ℝ :=
  gen G ⊤ (phi G) S + (n : ℝ) * ratio G S ^ (n+1) * gen G ⊤ (fun T ↦ (T.card : ℝ)) S

theorem ratio_nonneg (G : Graph n) (S : State n) : 0 ≤ ratio G S :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg) (Nat.cast_nonneg _)

theorem ratio_mul_card (hn : 2 ≤ n) (G : Graph n) (S : State n) :
    ratio G S * (S.card : ℝ) = (n : ℝ) * fix G ⊤ S := by
  by_cases h : S = ∅
  · simp [h, fix_empty hn]
  · exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr
      (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr h)))

private def gap (G : Graph n) (S T : State n) : ℝ :=
  phi G T - phi G S + (n : ℝ) * ratio G S ^ (n + 1) * ((T.card : ℝ) - S.card)
  - (((n : ℝ) + 1) * ratio G S ^ n * n) * (fix G ⊤ T - fix G ⊤ S)

private lemma gap_eq (hn : 2 ≤ n) (G : Graph n) (S T : State n) :
    gap G S T = (T.card : ℝ) * (ratio G T ^ (n+1) + (n : ℝ) * ratio G S ^ (n+1)
      - ((n : ℝ) + 1) * ratio G S ^ n * ratio G T) := by
  rw [gap, phi, phi, mul_assoc _ (n : ℝ) (_ - _), mul_sub (n : ℝ),
    ← ratio_mul_card hn G T, ← ratio_mul_card hn G S]
  ring

private def gain (G : Graph n) (S : State n) (i j : Fin n) : ℝ :=
  p G i j * gap G S (insert j S) + p (⊤ : Graph n) j i * gap G S (S.erase i)

/-- Subtract the tangent line. Its fixation term vanishes by harmonicity. -/
private lemma qty_eq (hn : 2 ≤ n) {G : Graph n} (hG : G.Connected) (S : State n) :
    qty G S = ∑ i ∈ S, ∑ j ∈ Sᶜ, gain G S i j := by
  let : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have harm := fix_harmonic hn hG SimpleGraph.connected_top S
  calc
    _ = qty G S - (((n : ℝ) + 1) * ratio G S ^ n * n) * gen G ⊤ (fix G ⊤) S := by
      simp only [harm, mul_zero, sub_zero]
    _ = _ := by
      simp only [qty, gen, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      unfold gain gap
      ring

private lemma drift_p_nonneg (G : Graph n) (i j : Fin n) : 0 ≤ p G i j := by
  unfold p
  split <;> positivity

private lemma drift_p_pos {G : Graph n} {i j : Fin n} (h : G.Adj i j) : 0 < p G i j := by
  have hpos : 0 < (nbr G i).card :=
    Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩⟩
  rw [p, ite_eq_left h]
  positivity

private lemma gap_nonneg (hn : 2 ≤ n) (G : Graph n) (S T : State n) : 0 ≤ gap G S T := by
  rw [gap_eq hn]
  exact mul_nonneg (Nat.cast_nonneg _)
    (tangent hn (ratio_nonneg G S) (ratio_nonneg G T))

private lemma ratio_of_gap_zero (hn : 2 ≤ n) {G : Graph n} {S T : State n}
    (ht : 0 < T.card) (h : gap G S T = 0) : ratio G T = ratio G S := by
  rw [gap_eq hn] at h
  exact (tangent_eq hn (ratio_nonneg G S) (ratio_nonneg G T)
    ((mul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr ht.ne'))).symm

private lemma gain_nonneg (hn : 2 ≤ n) (G : Graph n) (S : State n) (i j : Fin n) :
    0 ≤ gain G S i j :=
  add_nonneg (mul_nonneg (drift_p_nonneg G i j) (gap_nonneg hn G S _))
    (mul_nonneg (drift_p_nonneg ⊤ j i) (gap_nonneg hn G S _))

theorem qty_nonneg (hn : 2 ≤ n) {G : Graph n} (hG : G.Connected) (S : State n) :
    0 ≤ qty G S := by
  rw [qty_eq hn hG]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ gain_nonneg hn G S i j

private lemma vanish_of_qty_zero (hn : 2 ≤ n) {G : Graph n} (hG : G.Connected)
    {S : State n} (h : qty G S = 0) (i j : Fin n) (hi : i ∈ S) (hj : j ∈ Sᶜ) :
    p G i j * gap G S (insert j S) = 0 ∧ p (⊤ : Graph n) j i * gap G S (S.erase i) = 0 := by
  rw [qty_eq hn hG] at h
  have hrow := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ ↦
    Finset.sum_nonneg fun b _ ↦ gain_nonneg hn G S a b)).mp h i hi
  have hpair := (Finset.sum_eq_zero_iff_of_nonneg
    (fun b _ ↦ gain_nonneg hn G S i b)).mp hrow j hj
  exact (add_eq_zero_iff_of_nonneg
    (mul_nonneg (drift_p_nonneg G i j) (gap_nonneg hn G S _))
    (mul_nonneg (drift_p_nonneg ⊤ j i) (gap_nonneg hn G S _))).mp hpair

theorem ratio_erase_of_qty_zero (hn : 2 ≤ n) {G : Graph n} (hG : G.Connected)
    {S : State n} (hS : S ≠ Finset.univ) (hs : 2 ≤ S.card) (h : qty G S = 0)
    (i : Fin n) (hi : i ∈ S) : ratio G (S.erase i) = ratio G S := by
  have hh : (Sᶜ).Nonempty := Finset.nonempty_iff_ne_empty.mpr (by simpa using hS)
  obtain ⟨j, hj⟩ := hh
  have hji : j ≠ i := fun he ↦ Finset.mem_compl.mp hj (he.symm ▸ hi)
  have hp := drift_p_pos ((SimpleGraph.top_adj j i).mpr hji)
  have ht : 0 < (S.erase i).card := by
    rw [Finset.card_erase_of_mem hi]
    omega
  exact ratio_of_gap_zero hn ht
    ((mul_eq_zero.mp (vanish_of_qty_zero hn hG h i j hi hj).2).resolve_left hp.ne')

theorem ratio_insert_of_qty_zero (hn : 2 ≤ n) {G : Graph n} (hG : G.Connected)
    {S : State n} (h : qty G S = 0) (i j : Fin n) (hi : i ∈ S) (hj : j ∉ S)
    (ha : G.Adj i j) : ratio G (insert j S) = ratio G S := by
  have hz := (vanish_of_qty_zero hn hG h i j hi (Finset.mem_compl.mpr hj)).1
  exact ratio_of_gap_zero hn (Finset.card_pos.mpr (Finset.insert_nonempty j S))
    ((mul_eq_zero.mp hz).resolve_left (drift_p_pos ha).ne')

end Neutral
end

end

/-! ## TopCoeff -/

section

noncomputable section
namespace Neutral

/-- Weight of each individual state in a given layer. -/
def wt (n k : ℕ) : ℝ :=
  if k < n then (k.factorial : ℝ) * ((n-k-1).factorial : ℝ) else 0

lemma wt_pos {n k : ℕ} (hk : k < n) : 0 < wt n k := by
  simpa [wt, hk] using mul_pos (Nat.cast_pos (α := ℝ) |>.mpr (Nat.factorial_pos k))
      (Nat.cast_pos (α := ℝ) |>.mpr (Nat.factorial_pos (n-k-1)))

private lemma wt_pair {n k : ℕ} (hk : k+1 < n) :
    ((n : ℝ) - k - 1) * wt n (k + 1) = ((k : ℝ) + 1) * wt n k := by
  rw [wt, wt, ite_eq_left hk, ite_eq_left (by omega), Nat.factorial_succ k,
    show n - k - 1 = (n - (k + 1) - 1) + 1 by omega, Nat.factorial_succ]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub (show 1 ≤ n - (k+1) by omega),
    Nat.cast_sub (show k+1 ≤ n by omega)]
  ring

private lemma wt_end {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) * wt n (n - 1) = (n.factorial : ℝ) := by
  rcases n with _|n
  · omega
  · simp [wt, Nat.factorial_succ]

/-- After summing over all states, the two boundary contributions survive. -/
theorem top_coeff {n k : ℕ} (hn : 2 ≤ n) (hk : k ≤ n) (B z : ℝ)
    (h0 : k = 0 → B = 0) (hB : k = n → B = (n : ℝ)) :
    (wt n (k - 1) * B + wt n (k + 1) * ((n : ℝ) - k) * ((n : ℝ) - k - 1) /
      ((n : ℝ) - 1) - wt n k * ((k : ℝ) - B + k * ((n : ℝ) - k) / ((n : ℝ) - 1))) *
      ((k : ℝ) * z) +
      wt n k * ((n : ℝ) * z * ((k : ℝ) - B - k * ((n : ℝ) - k) / ((n : ℝ) - 1))) =
    if k = n then (n.factorial : ℝ) * n * z else if k = n-1 then -(n.factorial : ℝ) * z else 0 := by
  rcases hk.eq_or_lt with he | hlt
  · simp only [hB he, he, ite_true, sub_self, mul_zero, zero_mul, zero_div,
      add_zero, sub_zero, ← wt_end hn]
    ring
  · have hprev : (k : ℝ) * wt n (k-1) * B = ((n : ℝ) - k) * wt n k * B := by
      cases k with
      | zero => simp [h0]
      | succ t => simpa only [Nat.succ_sub_one, Nat.cast_succ, sub_add_eq_sub_sub] using
          congrArg (· * B) (wt_pair hlt).symm
    have hn' : (n : ℝ) - 1 ≠ 0 := by
      have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    calc
      _ = (k : ℝ) * ((n : ℝ) - k) / ((n : ℝ) - 1) *
          (((n : ℝ) - k - 1) * wt n (k+1) - ((k : ℝ) + 1) * wt n k) * z := by
        field_simp
        linear_combination z * ((n : ℝ) - 1) * hprev
      _ = _ := by
        rw [ite_eq_right hlt.ne]
        split
        · rename_i hk'
          rw [hk', Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, sub_sub_cancel,
            sub_self, zero_mul, sub_add_cancel, mul_one, div_self hn', ← wt_end hn]
          ring
        · rw [wt_pair (by omega), sub_self, mul_zero, zero_mul]

end Neutral
end

end

/-! ## TopSum -/

section

noncomputable section
namespace Neutral
open scoped Classical
variable {n : ℕ}

/-- All interior terms of the weighted sum cancel. -/
theorem qty_sum (hn : 2 ≤ n) {G : Graph n} (hG : G.Connected) :
    (∑ S : State n, wt n S.card * qty G S) =
      (n.factorial : ℝ) * ((n : ℝ) - ∑ i : Fin n, ratio G ({i} : State n)ᶜ ^ (n+1)) := by
  have he : ratio G Finset.univ = 1 := by
    simp [ratio, fix_full, div_self (Nat.cast_ne_zero.mpr (by omega : n ≠ 0) :
      (n : ℝ) ≠ 0)]
  have hbound := boundary_sum hn (fun S ↦ ratio G S ^ (n+1))
  rw [he, one_pow, mul_one] at hbound
  simp only [qty, mul_add (wt _ _), Finset.sum_add_distrib]
  rw [adjoint hn hG, ← Finset.sum_add_distrib, ← hbound]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [phi, gen_card hn hG]
  refine top_coeff hn (by simpa using Finset.card_le_univ S) _ _ ?_ ?_
  · intro hz
    simp [Finset.card_eq_zero.mp hz, internal]
  · intro hfull
    have hu : S = Finset.univ := (Finset.card_eq_iff_eq_univ S).mp (by simpa using hfull)
    rw [hu, internal_full hn hG]

end Neutral
end

end

/-! ## TopStrict -/

section

noncomputable section
namespace Neutral
open scoped Classical
variable {n : ℕ}

/-- Equality in the drift bound forces the normalized fixation probability to
be constant across all positive-rate transitions from S. -/
private lemma qty_zero_gen_card (hn : 2 ≤ n) {G : Graph n} (hG : G.Connected)
    {S : State n} (hS : S ≠ Finset.univ) (hs : 2 ≤ S.card) (h : qty G S = 0) :
    ratio G S * gen G ⊤ (fun T ↦ (T.card : ℝ)) S = 0 := by
  let : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have scale (T : State n) (ht : ratio G T = ratio G S) :
      ratio G S * ((T.card : ℝ) - S.card) = n * (fix G ⊤ T - fix G ⊤ S) := by
    rw [mul_sub, mul_sub, ← ratio_mul_card hn G T, ← ratio_mul_card hn G S, ht]
  calc
    _ = (n : ℝ) * gen G ⊤ (fix G ⊤) S := by
      simp only [gen, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
      rw [mul_add, mul_add, mul_left_comm (ratio G S) (p (⊤ : Graph n) j i),
        scale _ (ratio_erase_of_qty_zero hn hG hS hs h i hi),
        mul_left_comm (n : ℝ) (p (⊤ : Graph n) j i)]
      by_cases ha : G.Adj i j
      · rw [mul_left_comm (ratio G S) (p G i j), mul_left_comm (n : ℝ) (p G i j),
          scale _ (ratio_insert_of_qty_zero hn hG h i j hi (Finset.mem_compl.mp hj) ha)]
      · simp only [show p G i j = 0 from ite_eq_right ha, zero_mul, mul_zero]
    _ = 0 := by rw [fix_harmonic hn hG SimpleGraph.connected_top, mul_zero]

/-- A missing edge gives a two-mutant state with strictly positive surplus.
The expected change in its cardinality is strictly positive, which rules out
equality in every tangent comparison. -/
theorem exists_qty_pos (hn : 2 ≤ n) {G : Graph n} (hG : G.Connected) (hne : G ≠ ⊤) :
    ∃ S : State n, S.card < n ∧ 0 < qty G S := by
  let : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨S, hs, hi⟩ := exists_zero_pair hne
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  have hS : S ≠ Finset.univ := by
    intro heq
    rw [heq, internal_full hn hG] at hi
    exact (zero_lt_one.trans hn').ne' hi
  have hcard : S.card < n := by
    simpa using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hS)
  have hspos : 0 < S.card := by omega
  have hpos := fix_pos hn hG SimpleGraph.connected_top (Finset.card_pos.mp hspos)
  have hr : 0 < ratio G S := by
    unfold ratio
    positivity
  have hc : 0 < gen G ⊤ (fun T ↦ (T.card : ℝ)) S := by
    rw [gen_card hn hG, hi, hs]
    push_cast
    field_simp
    norm_num
  refine ⟨S, hcard, (qty_nonneg hn hG S).lt_of_ne ?_⟩
  exact fun h ↦ (mul_pos hr hc).ne' (qty_zero_gen_card hn hG hS hs.ge h.symm)

end Neutral
end

end

/-! ## TopMain -/

section

noncomputable section
namespace Neutral
open scoped ENNReal Classical

theorem complete_invades (n : ℕ) (hn : 2 ≤ n)
    (G : SimpleGraph (Fin n)) (hG : G.Connected) (hne : G ≠ ⊤) :
    1 / (n : ℝ≥0∞) < MoranProcess.uniformFixationProbability G ⊤ 1 := by
  apply uniform_of_gt hn
  have harm := fun i : Fin n ↦ fix_compl hn (A := ⊤) (B := G)
    (by have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
        exact SimpleGraph.connected_top) hG {i}
  have step (i : Fin n) :
      2 * (n : ℝ) - ((n : ℝ) - 1) * ratio G ({i} : State n)ᶜ ^ (n+1) ≤
        (n : ℝ) * ((n : ℝ) + 1) * fix ⊤ G {i} := by
    have ht := tangent hn (show (0:ℝ) ≤ 1 by norm_num) (ratio_nonneg G ({i} : State n)ᶜ)
    have he := ratio_mul_card hn G ({i} : State n)ᶜ
    simp only [one_pow, mul_one] at ht
    simp only [Finset.card_compl, Fintype.card_fin, Finset.card_singleton,
      Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one] at he
    linarith only [mul_nonneg (show 0 ≤ (n:ℝ)-1 by exact_mod_cast (show 0 ≤ (n:ℝ)-1 by
          linarith [show (1:ℝ) ≤ n by exact_mod_cast (show 1 ≤ n by omega)])) ht,
      congrArg (fun x : ℝ ↦ ((n:ℝ)+1)*x) he,
      congrArg (fun x : ℝ ↦ (n:ℝ)*((n:ℝ)+1)*x) (harm i)]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ step i)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum] at hsum
  have hstrict : 0 < ∑ S : State n, wt n S.card * qty G S := by
    obtain ⟨S, hs, hq⟩ := exists_qty_pos hn hG hne
    exact Finset.sum_pos' (fun T _ ↦ mul_nonneg (by unfold wt; split <;> positivity)
      (qty_nonneg hn hG T)) ⟨S, Finset.mem_univ _, mul_pos (wt_pos hs) hq⟩
  rw [qty_sum hn hG] at hstrict
  have hd : 1 < (n : ℝ) := by exact_mod_cast hn
  have hp := pos_of_mul_pos_right hstrict (by positivity : 0 ≤ (n.factorial : ℝ))
  have hp' := mul_pos (sub_pos.mpr hd) hp
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ (n : ℝ) * (n + 1))
  linarith only [hsum, hp']

end Neutral
end

end

/-! ## SmallNat -/

section

namespace Neutral
namespace Cert
variable {n : ℕ}

abbrev BitGraph (n : ℕ) := Fin n → Fin n → Bool

def den (n : ℕ) : ℕ := if n = 3 then 8 else 25

def missing (g : BitGraph n) (S : State n) : ℕ :=
  ∑ i ∈ S, ∑ j ∈ S, if i == j || g i j then 0 else 1

def score (g : BitGraph n) (S : State n) : ℕ :=
  if S.card = n then den n else
  if n = 3 then 2 * S.card + missing g S else
    6 * S.card + (if S.card = 2 then 2 else 1) * missing g S

def rate (g : BitGraph n) (i j : Fin n) : ℕ :=
  if g i j then 6 / (Finset.univ.filter fun t ↦ g i t).card else 0

def lhs (g : BitGraph n) (S : State n) : ℕ :=
  ∑ i ∈ S, ∑ j ∈ Sᶜ,
    (rate g i j * score g (insert j S) + (6 / (n-1)) * score g (S.erase i))

def rhs (g : BitGraph n) (S : State n) : ℕ :=
  ∑ i ∈ S, ∑ j ∈ Sᶜ, (rate g i j + 6 / (n-1)) * score g S

def b3 (a b c : Bool) : BitGraph 3 :=
  ![![false,a,b], ![a,false,c], ![b,c,false]]

def b4 (a b c d e f : Bool) : BitGraph 4 :=
  ![![false,a,b,c], ![a,false,d,e], ![b,d,false,f], ![c,e,f,false]]

end Cert
end Neutral

end

/-! ## SmallCert -/

section

namespace Neutral.Cert

theorem check3 : ∀ a b c : Bool, (a && b && c) = false →
    ∀ S ∈ (Finset.univ : State 3).powerset, lhs (b3 a b c) S ≤ rhs (b3 a b c) S := by
  decide +kernel

theorem check4 : ∀ a b c d e f : Bool, (a && b && c && d && e && f) = false →
    ∀ S ∈ (Finset.univ : State 4).powerset, lhs (b4 a b c d e f) S ≤ rhs (b4 a b c d e f) S := by
  decide +kernel

end Neutral.Cert

end

/-! ## SmallBridge -/

section

noncomputable section
namespace Neutral.Cert
open scoped Classical
variable {n : ℕ}

def bits (G : Graph n) : BitGraph n := fun i j ↦ decide (G.Adj i j)

def bound (G : Graph n) (S : State n) : ℝ := (score (bits G) S : ℝ) / (den n : ℝ)

private lemma six_div {d : ℕ} (hd : 0 < d) (hu : d ≤ 3) :
    ((6 / d : ℕ) : ℝ) = 6 * (1 / (d : ℝ)) := by
  interval_cases d <;> norm_num

private lemma rate_cast (hu : n ≤ 4) (G : Graph n) (i j : Fin n) :
    (rate (bits G) i j : ℝ) = 6 * p G i j := by
  by_cases he : G.Adj i j
  · have hp : 0 < (nbr G i).card :=
      Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩
    have hlt : (nbr G i).card < n := by
      simpa using Finset.card_lt_univ_of_notMem
        (show i ∉ nbr G i from by simp [nbr])
    simpa [bits, rate, p, he, nbr] using six_div hp (by omega)
  · simp [bits, rate, p, he]

theorem score_gen (hn : 3 ≤ n) (hu : n ≤ 4) {G : Graph n} (_hG : G.Connected)
    (S : State n) (h : lhs (bits G) S ≤ rhs (bits G) S) :
    gen G ⊤ (bound G) S ≤ 0 := by
  have hd : (0 : ℝ) < den n := by unfold den; split <;> norm_num
  have hleft : (lhs (bits G) S : ℝ) - rhs (bits G) S ≤ 0 :=
    sub_nonpos.mpr (Nat.cast_le.mpr h)
  have hdiff : (lhs (bits G) S : ℝ) - rhs (bits G) S =
      (6 * (den n : ℝ)) * gen G ⊤ (bound G) S := by
    simp only [lhs, rhs, gen, Nat.cast_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    have hji : j ≠ i := fun e ↦ Finset.mem_compl.mp hj (e.symm ▸ hi)
    simp only [Nat.cast_add, Nat.cast_mul, rate_cast hu, bound,
      p_top (by omega : 2 ≤ n) hji, six_div (d := n-1) (by omega) (by omega),
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have hn' : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    field_simp
    ring
  rw [hdiff] at hleft
  exact nonpos_of_mul_nonpos_right hleft (by positivity)

end Neutral.Cert
end

end

/-! ## SmallMax -/

section

noncomputable section
namespace Neutral
open scoped Classical
variable {n : ℕ}

private lemma gen_sub_compare (A B : Graph n) (f g : State n → ℝ) (S : State n) :
    gen A B (fun T ↦ f T - g T) S = gen A B f S - gen A B g S := by
  simp only [gen, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- A nonnegative boundary excess and nonpositive drift suffice for an upper certificate. -/
theorem small_compare (hn : 2 ≤ n) {G : Graph n} (hG : G.Connected) (F : State n → ℝ)
    (h0 : 0 ≤ F ∅) (h1 : 1 ≤ F Finset.univ) (hF : ∀ S, gen G ⊤ F S ≤ 0)
    (S : State n) : fix G ⊤ S ≤ F S := by
  let : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have htop : (⊤ : Graph n).Connected := SimpleGraph.connected_top
  have hs (T : State n) : 0 ≤ gen G ⊤ (fun R ↦ fix G ⊤ R - F R) T := by
    rw [gen_sub_compare, fix_harmonic hn hG htop, sub_nonneg]
    exact hF T
  refine sub_nonpos.mp (subharmonic_le htop hs ?_ ?_ S)
  · simpa only [fix_empty hn, sub_nonpos] using h0
  · simpa only [fix_full, sub_nonpos] using h1

end Neutral
end

end

/-! ## Small -/

section

noncomputable section
namespace Neutral
open scoped Classical
variable {n : ℕ}
namespace Cert


private theorem check_graph (hn : 3 ≤ n) (hu : n ≤ 4) {G : Graph n} (hne : G ≠ ⊤)
    (S : State n) : lhs (bits G) S ≤ rhs (bits G) S := by
  interval_cases n
  · let g := bits G
    have hb : bits G = b3 (g 0 1) (g 0 2) (g 1 2) := by
      funext i j
      fin_cases i <;> fin_cases j <;> simp [b3, g, bits] <;> exact G.adj_comm _ _
    rw [hb]
    refine check3 _ _ _ ?_ S (Finset.mem_powerset.mpr (Finset.subset_univ _))
    by_contra he
    have he' := Bool.eq_true_of_not_eq_false he
    simp only [Bool.and_eq_true] at he'
    rw [he'.1.1, he'.1.2, he'.2] at hb
    apply hne
    ext i j
    rw [← show bits G i j = true ↔ G.Adj i j from by simp [bits], hb]
    fin_cases i <;> fin_cases j <;> decide
  · let g := bits G
    have hb : bits G = b4 (g 0 1) (g 0 2) (g 0 3) (g 1 2) (g 1 3) (g 2 3) := by
      funext i j
      fin_cases i <;> fin_cases j <;> simp [b4, g, bits] <;> exact G.adj_comm _ _
    rw [hb]
    refine check4 _ _ _ _ _ _ ?_ S (Finset.mem_powerset.mpr (Finset.subset_univ _))
    by_contra he
    have he' := Bool.eq_true_of_not_eq_false he
    simp only [Bool.and_eq_true] at he'
    rw [he'.1.1.1.1.1, he'.1.1.1.1.2, he'.1.1.1.2, he'.1.1.2, he'.1.2, he'.2] at hb
    apply hne
    ext i j
    rw [← show bits G i j = true ↔ G.Adj i j from by simp [bits], hb]
    fin_cases i <;> fin_cases j <;> decide

end Cert

open Cert in
theorem small_uniform_lt (hn : 2 ≤ n) (hn' : n ≤ 4) {G : Graph n}
    (hG : G.Connected) (hne : G ≠ ⊤) : (∑ i : Fin n, fix G ⊤ {i}) < 1 := by
  have h3 : 3 ≤ n := by
    by_contra! h
    obtain ⟨S, hs, hi⟩ := exists_zero_pair hne
    have hu : S = Finset.univ := (Finset.card_eq_iff_eq_univ S).mp (by
      rw [Fintype.card_fin]
      omega)
    rw [hu, internal_full hn hG] at hi
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact hn0 hi
  have hf : 1 ≤ bound G Finset.univ := by
    have hd : (den n : ℝ) ≠ 0 := by unfold den; split <;> norm_num
    simp [bound, score, hd]
  have hdom := small_compare hn hG (bound G) (by unfold bound; positivity) hf
    (fun S ↦ score_gen h3 hn' hG S (check_graph h3 hn' hne S))
  apply (Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hdom {i})).trans_lt
  interval_cases n <;> norm_num [bound, score, missing, den]

end Neutral
end

end

/-! ## Dual -/

section

noncomputable section
namespace Neutral
open scoped Classical

variable {n : ℕ}

def bw (n k : ℕ) : ℝ :=
  if k = 0 ∨ k = n then 0 else
  ((n:ℝ)-1)*((k-1).factorial:ℝ)*((n-k).factorial:ℝ)/(n.factorial:ℝ)

def Occupies (G : Graph n) (g : State n → ℝ) (u v : ℝ) : Prop :=
  ∀ F : State n → ℝ,
  (∑ S : State n, bw n S.card * g S * gen G ⊤ F S) =
    (n : ℝ) * u * F ∅ + v * (F Finset.univ - F ∅) - u * ∑ i : Fin n, F {i}

def gam (n : ℕ) : ℝ := 1 / ((n:ℝ)-1)
def alp (n : ℕ) : ℝ := (1 - gam n) / 2
def bet (n : ℕ) : ℝ := 1 - 2 * gam n
def delt (n : ℕ) : ℝ := 2 / (2 + 7 * gam n / 5)
def sig (n : ℕ) : ℝ := 1 / (n:ℝ)
def expo (n : ℕ) : ℝ := 1 + sig n
def pot (n : ℕ) (x : ℝ) : ℝ := x ^ (expo n)
def der (n : ℕ) (x : ℝ) : ℝ := expo n * x ^ (sig n)
def divg (n : ℕ) (x y : ℝ) : ℝ := pot n x - pot n y - der n y * (x-y)

def av {α : Type*} (s : Finset α) (f : α → ℝ) : ℝ := (∑ i ∈ s, f i) / (s.card:ℝ)
def sites (n : ℕ) : Finset (Fin n) := Finset.univ
def others (i : Fin n) := (Finset.univ : State n).erase i
def rest (i j : Fin n) := (others i).erase j
def vmean (f : Fin n → ℝ) : ℝ := av Finset.univ f
def pmean (f : Fin n → Fin n → ℝ) : ℝ :=
  vmean fun i ↦ av (others i) (f i)
def tmean (f : Fin n → Fin n → Fin n → ℝ) : ℝ :=
  pmean fun i j ↦ av (rest i j) (f i j)
def mass (G : Graph n) (i j : Fin n) : ℝ :=
  ((n:ℝ)-1)*(p G i j + p G j i)/2
def pairT (G : Graph n) (g : State n → ℝ) (i j : Fin n) : ℝ :=
  (p G i j * g {i} + p G j i * g {j})/(p G i j + p G j i)
def pairZ (g : State n → ℝ) (i j : Fin n) : ℝ :=
  av (rest i j) fun l ↦ g {i,j,l}
def pairM (g : State n → ℝ) : ℝ := pmean fun i j ↦ g {i,j}

def edgeLoss (G : Graph n) (g : State n → ℝ) : ℝ :=
  vmean fun i ↦ ∑ j, p G i j * divg n (g {i}) (g {i,j})
def triLoss (g : State n → ℝ) : ℝ :=
  tmean fun i j l ↦ divg n (g {i,j,l}) (g {i,j})
def oneLoss (g : State n → ℝ) : ℝ :=
  vmean fun i ↦ divg n (g {i}) 1

end Neutral
end

end

/-! ## EntAv -/

section

namespace Neutral
noncomputable section
variable {n : ℕ} {α : Type*} {s : Finset α} {f g : α → ℝ}

lemma av_add (s : Finset α) (f g : α → ℝ) :
    av s (fun i ↦ f i + g i) = av s f + av s g := by
  simp only [av, Finset.sum_add_distrib, add_div]

lemma av_sub (s : Finset α) (f g : α → ℝ) :
    av s (fun i ↦ f i - g i) = av s f - av s g := by
  simp only [av, Finset.sum_sub_distrib, sub_div]

lemma av_mul (s : Finset α) (c : ℝ) (f : α → ℝ) :
    av s (fun i ↦ c * f i) = c * av s f := by
  simp only [av, ← Finset.mul_sum, mul_div_assoc]

lemma av_const (hs : s.Nonempty) (c : ℝ) : av s (fun _ ↦ c) = c := by
  simpa only [av, Finset.sum_const, nsmul_eq_mul] using
    mul_div_cancel_left₀ c (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hs).ne' :
      (s.card:ℝ) ≠ 0)

lemma av_nonneg (h : ∀ i ∈ s, 0 ≤ f i) : 0 ≤ av s f :=
  div_nonneg (Finset.sum_nonneg h) (Nat.cast_nonneg _)

lemma av_mono (h : ∀ i ∈ s, f i ≤ g i) : av s f ≤ av s g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum h) (Nat.cast_nonneg _)

lemma av_congr (h : ∀ i ∈ s, f i = g i) : av s f = av s g :=
  congrArg (fun x : ℝ ↦ x / (s.card : ℝ)) (Finset.sum_congr rfl h)

lemma av_divg (hs : s.Nonempty) (f : α → ℝ) (y : ℝ) :
    av s (fun i ↦ divg n (f i) y) =
      av s (fun i ↦ pot n (f i)) - pot n (av s f) + divg n (av s f) y := by
  simp only [divg, av_sub, av_const hs, av_mul]
  ring

lemma pmean_add (f g : Fin n → Fin n → ℝ) :
    pmean (fun i j ↦ f i j + g i j) = pmean f + pmean g := by
  simp only [pmean, vmean, av_add]

lemma pmean_mul (c : ℝ) (f : Fin n → Fin n → ℝ) :
    pmean (fun i j ↦ c * f i j) = c * pmean f := by
  simp only [pmean, vmean, av_mul]

lemma pmean_mono {f g : Fin n → Fin n → ℝ} (h : ∀ i j, i ≠ j → f i j ≤ g i j) :
    pmean f ≤ pmean g :=
  av_mono fun i _ ↦ av_mono fun j hj ↦ h i j (Finset.mem_erase.mp hj).1.symm

end
end Neutral

end

/-! ## Occupation -/

section

noncomputable section
namespace Neutral
open scoped Classical
variable {n : ℕ}

private def dirichlet (G : Graph n) : (State n → ℝ) →ₗ[ℝ] (State n → ℝ) where
  toFun f S := if S = ∅ ∨ S = Finset.univ then f S else gen G ⊤ f S
  map_add' f g := by
    ext S
    by_cases h : S = ∅ ∨ S = Finset.univ <;> simp [h, gen, add_sub_add_comm, mul_add,
      Finset.sum_add_distrib]
    ring
  map_smul' a f := by
    ext S
    by_cases h : S = ∅ ∨ S = Finset.univ <;> simp [h, gen, ← mul_sub, Finset.mul_sum, mul_add,
      mul_left_comm]

private lemma dirichlet_at (G : Graph n) (f : State n → ℝ) (S : State n) :
    dirichlet G f S = if S = ∅ ∨ S = Finset.univ then f S else gen G ⊤ f S := rfl

private lemma dirichlet_bij (hn : 2 ≤ n) (G : Graph n) :
    Function.Bijective (dirichlet G) := by
  suffices hi : Function.Injective (dirichlet G) from
    ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
  intro f g h
  have hfg : dirichlet G (f - g) = 0 := by rw [map_sub, h, sub_self]
  have h₀ : (f - g) ∅ = 0 := by simpa [dirichlet_at] using congrFun hfg ∅
  have h₁ : (f - g) Finset.univ = 0 := by
    simpa [dirichlet_at] using congrFun hfg Finset.univ
  have hh (S : State n) : gen G ⊤ (f - g) S = 0 := by
    by_cases hs : S = ∅ ∨ S = Finset.univ
    · rcases hs with rfl | rfl <;> simp [gen]
    simpa [dirichlet_at, hs] using congrFun hfg S
  have hh' (S : State n) : gen G ⊤ (fun T ↦ -(f - g) T) S = 0 := by
    rw [gen_neg, hh, neg_zero]
  let : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  apply sub_eq_zero.mp
  funext S
  exact le_antisymm (harmonic_le SimpleGraph.connected_top hh h₀.le h₁.le S)
    (neg_le_neg_iff.mp (harmonic_le SimpleGraph.connected_top hh'
      (neg_le_neg h₀.ge) (neg_le_neg h₁.ge) S))

private lemma dirichlet_source (hn : 2 ≤ n) (G : Graph n) (S : State n) :
    ∃ f : State n → ℝ, (∀ T, dirichlet G f T =
      if T = ∅ ∨ T = Finset.univ then 0 else if S = T then 1 else 0) ∧
      ∀ T, f T ≤ 0 := by
  obtain ⟨f,hf⟩ := (dirichlet_bij hn G).2
    (fun T ↦ if T = ∅ ∨ T = Finset.univ then 0 else if S = T then 1 else 0)
  refine ⟨f, congrFun hf, ?_⟩
  have h₀ : f ∅ = 0 := by simpa [dirichlet_at] using congrFun hf ∅
  have h₁ : f Finset.univ = 0 := by simpa [dirichlet_at] using congrFun hf Finset.univ
  let : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  refine subharmonic_le (A := G) SimpleGraph.connected_top ?_ h₀.le h₁.le
  intro T
  by_cases ht : T = ∅ ∨ T = Finset.univ
  · rcases ht with rfl | rfl <;> simp [gen]
  have hh := congrFun hf T
  simp only [dirichlet_at, ite_eq_right ht] at hh
  rw [hh]
  split <;> simp

private lemma harmonic_decomposition (hn : 2 ≤ n) {G : Graph n} (hG : G.Connected)
    (f : State n → State n → ℝ)
    (hf : ∀ S T, dirichlet G (f S) T =
      if T = ∅ ∨ T = Finset.univ then 0 else if S = T then 1 else 0)
    (F : State n → ℝ) :
    F = (fun _ ↦ F ∅) + (F Finset.univ - F ∅) • fix G ⊤ +
      ∑ S : State n, gen G ⊤ F S • f S := by
  let : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  apply (dirichlet_bij hn G).1
  rw [map_add, map_add, map_smul, map_sum]
  funext T
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, map_smul, hf]
  by_cases ht : T = ∅ ∨ T = Finset.univ
  · rcases ht with rfl | rfl <;> simp [dirichlet_at, fix_empty hn, fix_full]
  have hc : gen G ⊤ (fun _ ↦ F ∅) T = 0 := by simp [gen]
  simp [dirichlet_at, ht, fix_harmonic hn hG SimpleGraph.connected_top, hc]

private lemma occupation_raw (hn : 2 ≤ n) {G : Graph n} (hG : G.Connected) :
    ∃ a : State n → ℝ, (∀ S, 0 ≤ a S) ∧ ∀ F : State n → ℝ,
      (∑ S : State n, a S * gen G ⊤ F S) =
        (n : ℝ) * F ∅ + (∑ i : Fin n, fix G ⊤ {i}) * (F Finset.univ - F ∅) -
          ∑ i : Fin n, F {i} := by
  choose f hf hnonpos using dirichlet_source hn G
  refine ⟨fun S ↦ -(∑ i : Fin n, f S {i}), fun S ↦
    neg_nonneg.mpr (Finset.sum_nonpos fun i _ ↦ hnonpos S {i}), ?_⟩
  intro F
  have h := congrArg (fun U : State n → ℝ ↦ ∑ i : Fin n, U {i})
    (harmonic_decomposition hn hG f hf F)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum] at h
  rw [h, Finset.sum_comm (f := fun i S ↦ gen G ⊤ F S * f S {i})]
  simp only [mul_neg, ← Finset.mul_sum, Finset.sum_neg_distrib, mul_comm _ (gen G ⊤ F _)]
  ring

/-- The occupation measure of the transient states, with unit initial
mass on each singleton. Boundary values of its density are fixed separately,
since the generator vanishes there. -/
theorem occupation (hn : 2 ≤ n) {G : Graph n} (hG : G.Connected) :
    ∃ g : State n → ℝ, (∀ S, 0 ≤ g S) ∧ g ∅ = 0 ∧
      g Finset.univ = (∑ i : Fin n, fix G ⊤ {i}) ∧
      ∀ F : State n → ℝ, (∑ S : State n, bw n S.card * g S * gen G ⊤ F S) =
        (n : ℝ) * F ∅ + (∑ i : Fin n, fix G ⊤ {i}) * (F Finset.univ - F ∅) -
          ∑ i : Fin n, F {i} := by
  obtain ⟨a, ha, h⟩ := occupation_raw hn hG
  let : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have hbw (S : State n) (h₀ : S ≠ ∅) (h₁ : S ≠ Finset.univ) : 0 < bw n S.card := by
    have hlt : S.card < n := by
      simpa using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr h₁)
    have hc := Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr h₀)
    have hn' : 0 < (n : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hn)
    rw [bw, ite_eq_right (not_or.mpr ⟨hc, hlt.ne⟩)]
    positivity
  let g : State n → ℝ := fun S ↦ if S = ∅ then 0 else if S = Finset.univ then
    ∑ i : Fin n, fix G ⊤ {i} else a S / bw n S.card
  refine ⟨g, ?_, by simp [g], by simp [g, Finset.univ_nonempty.ne_empty], ?_⟩
  · intro S
    dsimp only [g]
    split
    · exact le_rfl
    rename_i h₀
    split
    · exact Finset.sum_nonneg fun i _ ↦ ENNReal.toReal_nonneg
    rename_i h₁
    exact div_nonneg (ha S) (hbw S h₀ h₁).le
  · intro F
    rw [← h F]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    by_cases hs : S = ∅ ∨ S = Finset.univ
    · rcases hs with rfl | rfl <;> simp [gen]
    obtain ⟨h₀, h₁⟩ := not_or.mp hs
    simp only [g, ite_eq_right h₀, ite_eq_right h₁, mul_div_cancel₀ _ (hbw S h₀ h₁).ne']

end Neutral
end

end

/-! ## Normalize -/

section

noncomputable section
namespace Neutral
open scoped Classical
variable {n : ℕ}

private lemma exit_zero (hn : 5 ≤ n) (G : Graph n) (S : State n) :
    gen G ⊤ (fun T ↦ if T = ∅ then 1 else 0) S =
      if S.card = 1 then 1 else 0 := by
  by_cases h0 : S = ∅
  · simp [h0, gen]
  have hstep (i : Fin n) (hi : i ∈ S) : S.erase i = ∅ ↔ S.card = 1 := by
    rw [← Finset.card_eq_zero, Finset.card_erase_of_mem hi]
    have hpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
    omega
  simp only [gen, ite_eq_right h0, Finset.insert_ne_empty, ite_false, sub_zero, mul_zero, zero_add]
  have hi : ∀ i ∈ S, ∀ j ∈ Sᶜ, p (⊤ : Graph n) j i * (if S.erase i = ∅ then (1:ℝ) else 0)
      = p (⊤ : Graph n) j i * (if S.card = 1 then (1:ℝ) else 0) :=
    fun i hi _ _ ↦ by simp only [hstep i hi]
  rw [Finset.sum_congr rfl (fun i hi' ↦ Finset.sum_congr rfl (hi i hi'))]
  simp only [← Finset.sum_mul, cut_death (show 2 ≤ n by omega)]
  have hr : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  split
  · next h => simp [h, div_self (sub_pos.mpr hr).ne']
  · simp

private lemma bw_one (hn : 5 ≤ n) : bw n 1 = ((n:ℝ)-1) / n := by
  have hfac : n.factorial = n*(n-1).factorial := by
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ n)] using Nat.factorial_succ (n-1)
  simp only [bw, show (1:ℕ) ≠ n by omega, one_ne_zero, or_self, ite_false, Nat.sub_self,
    Nat.factorial_zero, Nat.cast_one, mul_one, hfac, Nat.cast_mul]
  rw [mul_div_mul_right _ _ (by positivity)]

private lemma occupation_empty (hn : 5 ≤ n) {G : Graph n} {g : State n → ℝ}
    {v : ℝ} (ho : Occupies G g 1 v) :
    ((n:ℝ)-1) * vmean (fun i : Fin n ↦ g {i}) = (n:ℝ)-v := by
  let : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have h := ho (fun T ↦ if T = ∅ then 1 else 0)
  simp only [exit_zero hn, ite_true, Finset.univ_nonempty.ne_empty, ite_false,
    Finset.singleton_ne_empty, Finset.sum_const_zero, mul_one, zero_sub, mul_neg,
    sub_zero, ← sub_eq_add_neg, mul_ite, mul_zero, ← Finset.sum_filter] at h
  have he : Finset.univ.filter (fun S : State n ↦ S.card = 1) =
      Finset.univ.image (fun i : Fin n ↦ ({i} : State n)) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.card_eq_one]
    simp [eq_comm]
  rw [← h, he, Finset.sum_image Finset.singleton_injective.injOn]
  simp only [Finset.card_singleton, bw_one hn, ← Finset.mul_sum, vmean, av,
    Finset.card_univ, Fintype.card_fin]
  ring

private lemma scale_occ {G : Graph n} {g : State n → ℝ}
    {v : ℝ} (ho : Occupies G g 1 v) (c : ℝ) :
    Occupies G (fun S ↦ if S = Finset.univ then 1 else c * g S) c (c*v) := by
  intro F
  calc
    _ = c * ∑ S : State n, bw n S.card * g S * gen G ⊤ F S := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      by_cases he : S = Finset.univ
      · simp [he, gen]
      simp only [ite_eq_right he]
      ring
    _ = _ := by rw [ho F]; ring

private lemma alp_pos' (hn : 5 ≤ n) : 0 < alp n := by
  have hx : 5 ≤ (n:ℝ) := by exact_mod_cast hn
  unfold alp gam
  exact div_pos (sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))) (by norm_num)

private lemma singleton_mean (hn : 5 ≤ n) {g : State n → ℝ} {u : ℝ}
    (h : ∀ i : Fin n, g {i} = (n:ℝ)*u/(2*((n:ℝ)-1)) +
          alp n * av (others i) (fun j ↦ g {i,j})) :
    vmean (fun i : Fin n ↦ g {i}) = (n:ℝ)*u/(2*((n:ℝ)-1)) + alp n * pairM g := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  unfold vmean pairM pmean vmean
  rw [av_congr (fun i _ ↦ h i), av_add, av_const Finset.univ_nonempty, av_mul]

theorem normalized_occupation (hn : 5 ≤ n) {G : Graph n} (hG : G.Connected)
    (hbad : 1 ≤ ∑ i : Fin n, fix G ⊤ {i})
    (hsingle : ∀ {g : State n → ℝ} {u v : ℝ}, Occupies G g u v →
      ∀ i : Fin n, g {i} = (n:ℝ)*u/(2*((n:ℝ)-1)) +
        alp n * av (others i) (fun j ↦ g {i,j})) :
    ∃ (g : State n → ℝ) (u v : ℝ), (∀ S, 0 ≤ g S) ∧ g ∅ = 0 ∧ g Finset.univ = 1 ∧
      Occupies G g u v ∧ 1 ≤ v ∧ vmean (fun i : Fin n ↦ g {i}) = 1 ∧ pairM g ≤ 1 ∧
      ∀ i : Fin n, g {i} = 1 + alp n * (av (others i) (fun j ↦ g {i,j}) - pairM g) := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have hn1 : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hn0 : 0 < (n : ℝ) := zero_lt_one.trans hn1
  have hd := sub_pos.mpr hn1
  have hal := alp_pos' hn
  let J := ∑ i : Fin n, fix G ⊤ {i}
  obtain ⟨a, ha, ha0, _, h⟩ := occupation (by omega) hG
  have ho : Occupies G a 1 J := by
    intro F
    simpa only [mul_one, one_mul, J] using h F
  let M := vmean (fun i : Fin n ↦ a {i})
  have hMp : 0 < M := by
    have hpair : 0 ≤ pairM a := av_nonneg fun i _ ↦ av_nonneg fun j _ ↦ ha _
    unfold M
    rw [singleton_mean hn (hsingle ho)]
    exact add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg hal.le hpair)
  have hMl : M ≤ 1 := by
    apply le_of_mul_le_mul_left _ hd
    dsimp [M]
    rw [occupation_empty hn ho]
    dsimp [J]
    linarith only [hbad]
  let c := M⁻¹
  have hc : 1 ≤ c := one_le_inv₀ hMp |>.mpr hMl
  let g : State n → ℝ := fun S ↦ if S = Finset.univ then 1 else c * a S
  have hgo : Occupies G g c (c * J) := scale_occ ho c
  have huv : 1 ≤ c * J := one_le_mul_of_one_le_of_one_le hc hbad
  have hmean : vmean (fun i : Fin n ↦ g {i}) = 1 := by
    have hneq (i : Fin n) : ({i} : State n) ≠ Finset.univ := by
      intro he
      have hh := congrArg Finset.card he
      simp only [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at hh
      omega
    simp only [vmean, g, ite_eq_right (hneq _), av_mul]
    exact inv_mul_cancel₀ hMp.ne'
  have hs := hsingle hgo
  have H := (singleton_mean hn hs).symm.trans hmean
  refine ⟨g, c, c * J, ?_, ?_, by simp [g], hgo, huv, hmean, ?_, ?_⟩
  · intro S
    dsimp [g]
    split
    · norm_num
    · exact mul_nonneg (zero_le_one.trans hc) (ha S)
  · simp [g, ha0, Ne.symm Finset.univ_nonempty.ne_empty]
  · apply le_of_mul_le_mul_left _ hal
    have h' : 1 ≤ (n:ℝ)*c/(2*((n:ℝ)-1)) + alp n := by
      unfold alp gam
      field_simp
      nlinarith only [mul_nonneg hn0.le (sub_nonneg.mpr hc)]
    linarith only [H, h']
  · intro i
    rw [hs]
    linarith only [H]

end Neutral
end

end

/-! ## BalDensity -/

section

noncomputable section
namespace Neutral
open scoped Classical
variable {n : ℕ}

/-- Count a state and a site on either side of the same deletion. -/
private lemma balance_toggle (a : State n → Fin n → ℝ) :
    (∑ S : State n, ∑ i ∈ S, a S i) =
      ∑ S : State n, ∑ i ∈ Sᶜ, a (insert i S) i := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  apply Finset.sum_bij' (fun ⟨S, i⟩ _ ↦ ⟨S.erase i, i⟩)
    (fun ⟨S, i⟩ _ ↦ ⟨insert i S, i⟩)
  all_goals
    rintro ⟨S, i⟩ h
    have hi := (Finset.mem_sigma.mp h).2
    simp_all

private lemma balance_split {G : Graph n} (F : State n → ℝ) (S : State n) :
    gen G ⊤ F S =
      (∑ i ∈ S, ∑ j ∈ Sᶜ, p G i j * F (insert j S)) +
      (∑ i ∈ S, ∑ j ∈ Sᶜ, p (⊤ : Graph n) j i * F (S.erase i)) -
      ((∑ i ∈ S, ∑ j ∈ Sᶜ, p G i j) +
        ∑ i ∈ S, ∑ j ∈ Sᶜ, p (⊤ : Graph n) j i) * F S := by
  simp only [gen, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    add_mul, Finset.sum_mul]
  ring

private lemma balance_birth (G : Graph n) (g F : State n → ℝ) :
    (∑ S : State n, bw n S.card * g S * (∑ i ∈ S, ∑ j ∈ Sᶜ, p G i j * F (insert j S))) =
      ∑ S : State n, bw n (S.card - 1) *
        (∑ j ∈ S, (∑ i ∈ S, p G i j) * g (S.erase j)) * F S := by
  simp_rw [Finset.sum_comm (f := fun i j ↦ p G i j * F (insert j _)), Finset.mul_sum]
  refine Eq.trans (b := ∑ S : State n, (∑ j ∈ S, ∑ i ∈ S.erase j,
    bw n (S.erase j).card * g (S.erase j) * (p G i j * F S))) ?_ ?_
  · rw [balance_toggle]
    exact Finset.sum_congr rfl fun S _ ↦ Finset.sum_congr rfl fun j hj ↦
      by rw [Finset.erase_insert (Finset.mem_compl.mp hj)]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.card_erase_of_mem hj, ← Finset.add_sum_erase S _ hj]
  simp only [show p G j j = 0 by simp [p], zero_add]
  simp only [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma balance_death (hn : 2 ≤ n) (g F : State n → ℝ) :
    (∑ S : State n, bw n S.card * g S *
      (∑ i ∈ S, ∑ j ∈ Sᶜ, p (⊤ : Graph n) j i * F (S.erase i))) =
      ∑ S : State n, bw n (S.card + 1) * (((n : ℝ) - S.card - 1) / ((n : ℝ) - 1)) *
        (∑ i ∈ Sᶜ, g (insert i S)) * F S := by
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [balance_toggle]
  refine Finset.sum_congr rfl fun S _ ↦ Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' := Finset.mem_compl.mp hi
  rw [Finset.erase_insert hi', Finset.card_insert_of_notMem hi']
  have hs : S.card + 1 ≤ n := by
    simpa [Finset.card_insert_of_notMem hi'] using Finset.card_le_univ (insert i S)
  have hr (j : Fin n) (hj : j ∈ (insert i S)ᶜ) :
      p (⊤ : Graph n) j i = 1 / ((n : ℝ) - 1) :=
    p_top hn (fun he ↦ Finset.mem_compl.mp hj (by rw [he]; exact Finset.mem_insert_self i S))
  have hh : (∑ j ∈ (insert i S)ᶜ, p (⊤ : Graph n) j i) =
      ((n : ℝ) - S.card - 1) / ((n : ℝ) - 1) := by
    rw [Finset.sum_congr rfl hr, Finset.sum_const, nsmul_eq_mul,
      Finset.card_compl, Fintype.card_fin, Finset.card_insert_of_notMem hi',
      Nat.cast_sub hs, Nat.cast_add, Nat.cast_one]
    ring
  rw [← Finset.mul_sum, ← Finset.sum_mul, hh]
  ring

theorem density_adjoint (hn : 2 ≤ n) {G : Graph n} (hG : G.Connected)
    (g F : State n → ℝ) :
    (∑ S : State n, bw n S.card * g S * gen G ⊤ F S) =
      ∑ S : State n, (bw n (S.card - 1) *
        (∑ j ∈ S, (∑ i ∈ S, p G i j) * g (S.erase j)) +
        bw n (S.card + 1) * (((n : ℝ) - S.card - 1) / ((n : ℝ) - 1)) *
          (∑ i ∈ Sᶜ, g (insert i S)) -
        bw n S.card * g S * ((S.card : ℝ) - internal G S +
          S.card * ((n : ℝ) - S.card) / ((n : ℝ) - 1))) * F S := by
  simp_rw [balance_split, cut_birth hn hG, cut_death hn]
  conv_lhs =>
    simp only [mul_sub (bw n _ * g _), mul_add (bw n _ * g _),
      Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [balance_birth, balance_death hn, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  ring

theorem balance_at (hn : 2 ≤ n) {G : Graph n} (hG : G.Connected)
    {g : State n → ℝ} {u v : ℝ} (ho : Occupies G g u v)
    (S : State n) (h0 : S ≠ ∅) (h1 : S ≠ Finset.univ) :
    bw n (S.card - 1) * (∑ j ∈ S, (∑ i ∈ S, p G i j) * g (S.erase j)) +
      bw n (S.card + 1) * (((n : ℝ) - S.card - 1) / ((n : ℝ) - 1)) *
        (∑ i ∈ Sᶜ, g (insert i S)) -
      bw n S.card * g S * ((S.card : ℝ) - internal G S +
        S.card * ((n : ℝ) - S.card) / ((n : ℝ) - 1)) =
    -u * (∑ i : Fin n, if {i} = S then (1 : ℝ) else 0) := by
  have h := ho (fun T ↦ if T = S then 1 else 0)
  rw [density_adjoint hn hG] at h
  simpa [Ne.symm h0, Ne.symm h1, mul_ite] using h

end Neutral
end

end

/-! ## Balance -/

section

noncomputable section
namespace Neutral
open scoped Classical
variable {n : ℕ}

private theorem bal_bw_one (hn : 5 ≤ n) : bw n 1 = ((n : ℝ) - 1) / n := by
  obtain _ | m := n
  all_goals try omega
  have hc : 0 < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [bw, ite_eq_right (by omega), Nat.factorial_succ]
  norm_num [Nat.factorial_succ, show m + 1 - 1 = m by omega]
  field_simp

private theorem bal_bw_two (hn : 5 ≤ n) : bw n 2 = 1 / (n : ℝ) := by
  obtain _ | _ | m := n
  all_goals try omega
  have hc : 0 < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [bw, ite_eq_right (by omega), Nat.factorial_succ, Nat.factorial_succ]
  norm_num [Nat.factorial_succ, show m + 1 + 1 - 2 = m by omega]
  field_simp

private theorem bal_bw_three (hn : 5 ≤ n) : bw n 3 = 2 / ((n : ℝ) * (n - 2 : ℝ)) := by
  obtain _ | _ | _ | m := n
  all_goals try omega
  have hc : 0 < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [bw, ite_eq_right (by omega), Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
  norm_num [Nat.factorial_succ, show m + 1 + 1 + 1 - 3 = m by omega]
  field_simp [show (m : ℝ) + 1 + 1 + 1 - 2 ≠ 0 by linarith [Nat.cast_nonneg (α := ℝ) m]]
  ring

private theorem bal_t (G : Graph n) (g : State n → ℝ) (i j : Fin n) :
    (p G i j + p G j i) * pairT G g i j = p G i j * g {i} + p G j i * g {j} := by
  by_cases h : p G i j + p G j i = 0
  · have hi : 0 ≤ p G i j := by unfold p; split <;> positivity
    have hj : 0 ≤ p G j i := by unfold p; split <;> positivity
    simp [show p G i j = 0 by linarith, show p G j i = 0 by linarith]
  · exact mul_div_cancel₀ _ h

private theorem bal_av (hn : 5 ≤ n) (g : State n → ℝ) (i : Fin n) :
    (∑ j ∈ ({i} : State n)ᶜ, g (insert j {i})) =
      ((n : ℝ) - 1) * av (others i) (fun j ↦ g {i,j}) := by
  have hc : ({i} : State n)ᶜ = others i := by ext k; simp [others]
  have hcard : ((others i).card : ℝ) = (n : ℝ) - 1 := by
    simp [others, Finset.card_erase_of_mem, Nat.cast_sub (show 1 ≤ n by omega)]
  have hn' : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  rw [hc, av, hcard, mul_div_cancel₀ _ (sub_pos.mpr hn').ne']
  exact Finset.sum_congr rfl fun j _ ↦ congrArg g (Finset.pair_comm j i)

private theorem bal_z (hn : 5 ≤ n) (g : State n → ℝ) (i j : Fin n) (hij : i ≠ j) :
    (∑ l ∈ ({i,j} : State n)ᶜ, g (insert l {i,j})) =
      ((n : ℝ) - 2) * pairZ g i j := by
  have hc : ({i,j} : State n)ᶜ = rest i j := by ext k; simp [rest, others, and_comm]
  have hcard : ((rest i j).card : ℝ) = (n : ℝ) - 2 := by
    rw [← hc, Finset.card_compl, Fintype.card_fin, Finset.card_pair hij,
      Nat.cast_sub (show 2 ≤ n by omega), Nat.cast_ofNat]
  have hn' : 2 < (n : ℝ) := by exact_mod_cast (show 2 < n by omega)
  rw [hc, pairZ, av, hcard, mul_div_cancel₀ _ (sub_pos.mpr hn').ne']
  exact Finset.sum_congr rfl fun l _ ↦ congrArg g (by rw [Finset.insert_comm l i, Finset.pair_comm l j])

private theorem bal_arrive (G : Graph n) (g : State n → ℝ) (i j : Fin n) (hij : i ≠ j) :
    (∑ b ∈ ({i,j} : State n), (∑ a ∈ ({i,j} : State n), p G a b) *
      g (({i,j} : State n).erase b)) = (p G i j + p G j i) * pairT G g i j := by
  rw [bal_t]
  simp [hij, show ({i,j} : State n).erase j = {i} by rw [Finset.pair_comm i j]; simp [Ne.symm hij], p, add_comm]

private theorem bal_internal (G : Graph n) (i j : Fin n) (hij : i ≠ j) :
    internal G {i,j} = p G i j + p G j i := by
  simp [internal, hij, p]

private theorem bal_empty (i j : Fin n) (hij : i ≠ j) :
    (∑ l : Fin n, if ({l} : State n) = {i,j} then (1 : ℝ) else 0) = 0 := by
  have he (l : Fin n) : ({l} : State n) ≠ {i,j} := fun e ↦ by simpa [hij] using congrArg Finset.card e
  simp [he]

private theorem bal_pair_alg {N x t a z : ℝ} (hN : 5 ≤ N)
    (h : (N - 1) / N * (x * t) + 2 / (N * (N - 2)) * ((N - 2 - 1) / (N - 1)) *
      ((N - 2) * z) - 1 / N * a * (2 - x + 2 * (N - 2) / (N - 1)) = 0) :
    (N - 1) * x / 2 * (t + 1 / (N - 1) * a) =
      (2 - 1 / (N - 1)) * a - (1 - 2 * (1 / (N - 1))) * z := by
  field_simp [show N - 1 ≠ 0 by linarith, show N - 2 ≠ 0 by linarith] at h ⊢
  linear_combination h

private theorem bal_one_alg {N u a z : ℝ} (hN : 5 ≤ N)
    (h : 1 / N * ((N - 1 - 1) / (N - 1)) * ((N - 1) * z) -
      (N - 1) / N * a * (1 + (N - 1) / (N - 1)) = -u) :
    a = N * u / (2 * (N - 1)) + ((1 - 1 / (N - 1)) / 2) * z := by
  field_simp [show N - 1 ≠ 0 by linarith] at h ⊢
  linear_combination -h

theorem pair_balance (hn : 5 ≤ n) {G : Graph n} (hG : G.Connected)
    {g : State n → ℝ} {u v : ℝ} (ho : Occupies G g u v)
    (i j : Fin n) (hij : i ≠ j) :
    mass G i j * (pairT G g i j + gam n * g {i,j}) =
      (2 - gam n) * g {i,j} - bet n * pairZ g i j := by
  have hfull : ({i,j} : State n) ≠ Finset.univ := fun e ↦ by
    have := congrArg Finset.card e
    simp [hij] at this
    omega
  have hb := balance_at (by omega) hG ho {i,j} (by simp) hfull
  rw [Finset.card_pair hij, bal_arrive G g i j hij, bal_internal G i j hij, bal_empty i j hij,
    bal_z hn g i j hij, Nat.cast_ofNat, show (2:ℕ) - 1 = 1 by rfl, bal_bw_one hn, bal_bw_two hn,
    show (2:ℕ) + 1 = 3 by rfl, bal_bw_three hn, mul_zero] at hb
  exact bal_pair_alg (by exact_mod_cast hn) hb

theorem singleton_balance (hn : 5 ≤ n) {G : Graph n} (hG : G.Connected)
    {g : State n → ℝ} {u v : ℝ} (ho : Occupies G g u v)
    (i : Fin n) :
    g {i} = (n : ℝ) * u / (2 * ((n : ℝ) - 1)) +
      alp n * av (others i) (fun j ↦ g {i,j}) := by
  have hfull : ({i} : State n) ≠ Finset.univ := fun e ↦ by
    have := congrArg Finset.card e
    simp at this
    omega
  have hb := balance_at (by omega) hG ho {i} (by simp) hfull
  simp only [Finset.card_singleton, bal_av hn g i, Nat.cast_one, Nat.sub_self,
    show (1:ℕ) + 1 = 2 by rfl, bal_bw_one hn, bal_bw_two hn, show bw n 0 = 0 by simp [bw],
    zero_mul, zero_add, show internal G {i} = 0 by simp [internal, p], sub_zero,
    one_mul, Finset.singleton_inj, Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_one] at hb
  exact bal_one_alg (by exact_mod_cast hn) hb

end Neutral
end

end

/-! ## Loss -/

section

noncomputable section
namespace Neutral
open scoped Classical
variable {n : ℕ}

def cost (g : State n → ℝ) (S T : State n) : ℝ :=
  ((T.card : ℝ)-1)*divg n (g S) (g T)

def loss (G : Graph n) (g : State n → ℝ) (S : State n) : ℝ :=
  bw n S.card * ∑ i ∈ S, ∑ j ∈ Sᶜ,
    (p G i j * cost g S (insert j S) + p (⊤ : Graph n) j i * cost g S (S.erase i))

end Neutral
end

end

/-! ## Power -/

section

noncomputable section
namespace Neutral

variable {n : ℕ}

theorem pow_sig_nat (hn : 5 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    (x ^ sig n) ^ n = x := by
  rw [← Real.rpow_mul_natCast hx, sig, one_div, inv_mul_cancel₀
    (Nat.cast_ne_zero.mpr (by omega : n ≠ 0)), Real.rpow_one]

theorem pot_eq_mul_sig (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : pot n x = x * x ^ sig n := by
  rw [pot, expo, Real.rpow_add_of_nonneg hx zero_le_one (by unfold sig; positivity), Real.rpow_one]

theorem divg_formula (_hn : 5 ≤ n) {x y : ℝ} (hy : 0 ≤ y) :
    divg n x y = pot n x + sig n * pot n y - der n y * x := by
  simp only [divg, pot_eq_mul_sig n hy, der, expo]
  ring

private lemma divg_scaled (hn : 5 ≤ n) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (n : ℝ) * divg n x y = (y ^ sig n) ^ (n+1) + (n : ℝ) * (x ^ sig n) ^ (n+1) -
       ((n : ℝ)+1) * (x ^ sig n) ^ n * (y ^ sig n) := by
  rw [divg_formula hn hy, pot_eq_mul_sig n hx, pot_eq_mul_sig n hy, pow_succ, pow_succ,
    pow_sig_nat hn hx, pow_sig_nat hn hy, der, expo]
  have hn0 : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hs : (n:ℝ) * sig n = 1 := by rw [sig, one_div, mul_inv_cancel₀ hn0]
  linear_combination (y * y ^ sig n - x * y ^ sig n) * hs

theorem divg_nonneg (hn : 5 ≤ n) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ divg n x y := by
  have hn0 : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  exact nonneg_of_mul_nonneg_right (le_trans
    (tangent (n := n) (by omega) (Real.rpow_nonneg hx (sig n)) (Real.rpow_nonneg hy (sig n)))
    (divg_scaled hn hx hy).ge) hn0

theorem divg_eq (hn : 5 ≤ n) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (he : divg n x y = 0) : x = y := by
  have hr := tangent_eq (n := n) (by omega) (Real.rpow_nonneg hx (sig n))
    (Real.rpow_nonneg hy (sig n)) ((divg_scaled hn hx hy).symm.trans
      ((congrArg (fun z : ℝ ↦ (n:ℝ) * z) he).trans (mul_zero _)))
  exact (pow_sig_nat hn hx).symm.trans ((congrArg (fun z : ℝ ↦ z ^ n) hr).trans
    (pow_sig_nat hn hy))

end Neutral
end

end

/-! ## BotCoeff -/

section

noncomputable section
namespace Neutral
open scoped Classical
variable {n k : ℕ}

private lemma bw_adj (hk : 1 ≤ k) (hkn : k + 1 < n) :
    ((n : ℝ) - k) * bw n (k + 1) = (k : ℝ) * bw n k := by
  rw [bw, bw, ite_eq_right (by omega), ite_eq_right (by omega),
    Nat.add_sub_cancel, show n - k = (n - (k + 1)) + 1 by omega, Nat.factorial_succ]
  have hkfac : k.factorial = k * (k - 1).factorial := by
    simpa only [Nat.sub_add_cancel hk] using Nat.factorial_succ (k - 1)
  rw [hkfac, show n - (k + 1) + 1 = n - k by omega]
  simp only [Nat.cast_mul, Nat.cast_sub (show k ≤ n by omega)]
  ring

private lemma bw_bot_one (hn : 2 ≤ n) : (n : ℝ) * bw n 1 = (n : ℝ) - 1 := by
  cases n with
  | zero => omega
  | succ m =>
    rw [bw, ite_eq_right (by omega), Nat.factorial_succ]
    have hc : 0 < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    simp only [Nat.add_sub_cancel, Nat.sub_self, Nat.factorial_zero,
      Nat.cast_zero, zero_add, mul_one, Nat.cast_mul, Nat.cast_succ, add_sub_cancel_right]
    field_simp

private lemma bw_bot_last (hn : 2 ≤ n) : (n : ℝ) * ((n : ℝ) - 1) * bw n (n - 1) =
    (n : ℝ) - 1 := by
  rcases n with _ | _ | m
  · omega
  · omega
  · rw [bw, ite_eq_right (by omega), Nat.factorial_succ, Nat.factorial_succ]
    have hc : 0 < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    simp only [Nat.add_sub_cancel, Nat.add_sub_cancel_left, Nat.factorial_one,
      Nat.cast_zero, zero_add, mul_one, Nat.cast_mul, Nat.cast_succ, add_sub_cancel_right]
    field_simp

/-- Cancellation of all transient layer terms for the weight bw. -/
theorem bot_coeff (hn : 2 ≤ n) (hk : k ≤ n) (B z : ℝ)
    (h0 : k = 0 → B = 0) (h1 : k = 1 → B = 0) (hB : k = n → B = (n : ℝ)) :
    (bw n (k - 1) * B + bw n (k + 1) * ((n : ℝ) - k) * ((n : ℝ) - k - 1) /
      ((n : ℝ) - 1) - bw n k * ((k : ℝ) - B + k * ((n : ℝ) - k) / ((n : ℝ) - 1))) *
      (((k : ℝ) - 1) * z) +
      bw n k * ((n : ℝ) * z * ((k : ℝ) - B - k * ((n : ℝ) - k) / ((n : ℝ) - 1))) =
    if k = n then ((n : ℝ) - 1) * z else if k = 0 then -((n : ℝ) - 1) * z else 0 := by
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  rcases hk.eq_or_lt with he | hlt
  · simp only [hB he, he, ite_true, sub_self, mul_zero, zero_mul, zero_div,
      add_zero, sub_zero]
    linear_combination z * bw_bot_last hn
  rw [ite_eq_right hlt.ne]
  by_cases hz : k = 0
  · simp only [h0 hz, hz, ite_true, Nat.cast_zero, mul_zero, zero_mul, zero_div,
      add_zero, zero_add, sub_zero]
    rw [mul_div_cancel_right₀ _ (sub_ne_zero.mpr hn'.ne')]
    linear_combination (-z) * bw_bot_one hn
  rw [ite_eq_right hz]
  have hprev : ((k : ℝ) - 1) * bw n (k - 1) * B =
      ((n : ℝ) - k + 1) * bw n k * B := by
    by_cases hk1 : k = 1
    · simp [h1 hk1]
    have hw := bw_adj (n := n) (k := k - 1) (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega), Nat.cast_sub (by omega : 1 ≤ k),
      Nat.cast_one, sub_sub_eq_add_sub] at hw
    linear_combination -B * hw
  have hnext : (((n : ℝ) - k) * bw n (k + 1) - k * bw n k) * ((n : ℝ) - k - 1) = 0 := by
    rcases (show k+1 ≤ n by omega).eq_or_lt with h | h
    · simp [← h]
    · rw [bw_adj (by omega) h, sub_self, zero_mul]
  field_simp
  linear_combination z * ((n : ℝ) - 1) * hprev + z * ((k : ℝ) - 1) * hnext

/-- Discrete summation by parts for the weight that starts at singleton states. -/
theorem bot_sum (hn : 2 ≤ n) {G : Graph n} (hG : G.Connected) (F : State n → ℝ) :
    (∑ S : State n, bw n S.card * (gen G ⊤ (fun T ↦ ((T.card : ℝ) - 1) * F T) S +
      (n : ℝ) * F S * gen G ⊤ (fun T ↦ (T.card : ℝ)) S)) =
    ((n : ℝ) - 1) * (F Finset.univ - F ∅) := by
  simp only [mul_add (bw _ _), Finset.sum_add_distrib]
  rw [adjoint hn hG, ← Finset.sum_add_distrib]
  refine Eq.trans (b := ∑ S : State n,
    ((if S = Finset.univ then ((n : ℝ) - 1) * F S else 0) -
     (if S = ∅ then ((n : ℝ) - 1) * F S else 0))) ?_ ?_
  · refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [gen_card hn hG]
    have hfull : S.card = n ↔ S = Finset.univ := by
      simpa using Finset.card_eq_iff_eq_univ S
    have h0 : S.card = 0 → internal G S = 0 := by
      intro hs
      simp [Finset.card_eq_zero.mp hs, internal]
    have h1 : S.card = 1 → internal G S = 0 := by
      intro hs
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hs
      simp [internal, p]
    have hB : S.card = n → internal G S = (n : ℝ) := by
      intro hs
      rw [hfull.mp hs, internal_full hn hG]
    rw [bot_coeff hn (by simpa using S.card_le_univ) _ _ h0 h1 hB]
    by_cases hs : S.card = n
    · rw [ite_eq_left hs, ite_eq_left (hfull.mp hs),
        ite_eq_right (mt Finset.card_eq_zero.mpr (by omega : S.card ≠ 0)), sub_zero]
    · rw [ite_eq_right hs, ite_eq_right (mt hfull.mpr hs)]
      by_cases hz : S = ∅ <;> simp [hz]
      ring
  · simp [Finset.sum_sub_distrib, mul_sub]

end Neutral
end

end

/-! ## Dissipation -/

section

noncomputable section
namespace Neutral
open scoped Classical
variable {n : ℕ}

private lemma cost_balance (g : State n → ℝ) (hs : sig n * n = 1)
    (h : ∀ T, der n (g T) * g T = (1 + sig n) * pot n (g T)) (S T : State n) :
    cost g S T =
      sig n * (((T.card : ℝ) - 1) * pot n (g T) - ((S.card : ℝ) - 1) * pot n (g S) +
        (n : ℝ) * pot n (g S) * ((T.card : ℝ) - S.card)) -
      g S * (((T.card : ℝ) - 1) * der n (g T) - ((S.card : ℝ) - 1) * der n (g S)) := by
  unfold cost divg
  linear_combination ((T.card : ℝ) - 1) * h T - ((S.card : ℝ) - 1) * h S -
    (((T.card : ℝ) - S.card) * pot n (g S)) * hs

private lemma loss_balance (G : Graph n) (g : State n → ℝ) (hs : sig n * n = 1)
    (h : ∀ T, der n (g T) * g T = (1 + sig n) * pot n (g T)) (S : State n) :
    loss G g S =
      sig n * (bw n S.card * (gen G ⊤ (fun T ↦ ((T.card : ℝ) - 1) * pot n (g T)) S +
        (n : ℝ) * pot n (g S) * gen G ⊤ (fun T ↦ (T.card : ℝ)) S)) -
      bw n S.card * g S * gen G ⊤ (fun T ↦ ((T.card : ℝ) - 1) * der n (g T)) S := by
  simp only [loss, gen, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    linear_combination bw n S.card * p G i j * cost_balance g hs h S (insert j S) +
      bw n S.card * p (⊤ : Graph n) j i * cost_balance g hs h S (S.erase i)

/-- Summing the loss against the occupation density leaves only the two boundary values. -/
theorem total_loss (hn : 5 ≤ n) {G : Graph n} (hG : G.Connected)
    {g : State n → ℝ} (hg : ∀ S, 0 ≤ g S) (h0 : g ∅ = 0) (hf : g Finset.univ = 1)
    {u v : ℝ} (hv : 1 ≤ v) (ho : Occupies G g u v) :
    (∑ S, loss G g S) ≤ -((n : ℝ)-1) := by
  have eq : ∀ S, loss G g S = _ := loss_balance G g
    (one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega : n ≠ 0))) fun T ↦ by
      rw [pot_eq_mul_sig n (hg T), der, expo, mul_assoc, mul_comm (_ ^ sig n)]
  simp_rw [eq, Finset.sum_sub_distrib, ← Finset.mul_sum, bot_sum (by omega : 2 ≤ n) hG
    (fun T ↦ pot n (g T)), ho (fun T ↦ ((T.card : ℝ) - 1) * der n (g T))]
  simp [hf, h0, der, pot, expo,
    Real.zero_rpow (show sig n ≠ 0 from div_ne_zero one_ne_zero (Nat.cast_ne_zero.mpr (by omega))),
    Real.zero_rpow (show 1 + sig n ≠ 0 by unfold sig; positivity)]
  linarith only [mul_nonneg (sub_nonneg.mpr hv)
    (mul_nonneg (sub_nonneg.mpr (show 1 ≤ (n : ℝ) by exact_mod_cast (show 1 ≤ n by omega)))
      (show 0 ≤ 1 + sig n by unfold sig; positivity))]

end Neutral
end

end

/-! ## LayerDef -/

section

noncomputable section
namespace Neutral
open scoped Classical
variable {n : ℕ}

def extra (G : Graph n) (g : State n → ℝ) (S : State n) : ℝ :=
  bw n S.card * ∑ i ∈ S, ∑ j ∈ Sᶜ,
    (p G i j * (if 3 ≤ (insert j S).card then cost g S (insert j S) else 0) +
      p (⊤ : Graph n) j i * (if 3 ≤ (S.erase i).card then cost g S (S.erase i) else 0))

end Neutral
end

end

/-! ## StrictDual -/

section

noncomputable section
namespace Neutral
open scoped Classical
variable {n : ℕ}

private lemma nonconstant_pair_or_triple (hn : 5 ≤ n) {G : Graph n} (hne : G ≠ ⊤)
    {g : State n → ℝ}
    (hp : ∀ i j : Fin n, i ≠ j → mass G i j * (pairT G g i j + gam n * g {i,j}) =
      (2 - gam n) * g {i,j} - bet n * pairZ g i j) :
    ∃ S : State n, 2 ≤ S.card ∧ g S ≠ 1 := by
  by_contra! h
  obtain ⟨i, j, hij, ha⟩ := SimpleGraph.ne_top_iff_exists_not_adj.mp hne
  have h' : ¬ G.Adj j i := fun hji ↦ ha hji.symm
  have hmass : mass G i j = 0 := by simp [mass, p, ha, h']
  have hpair : ({i,j} : State n).card = 2 := by simp [hij]
  have htriple (l : Fin n) : g {i,j,l} = 1 := h _
    (hpair.ge.trans (Finset.card_le_card (by simp)))
  have hrest : (rest i j).card = n - 2 := by
    rw [rest, others, Finset.card_erase_of_mem (by simp [hij.symm]),
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega
  have hz : pairZ g i j = 1 := by
    simp only [pairZ, av, htriple, Finset.sum_const, nsmul_eq_mul, mul_one, hrest]
    exact div_self (by exact_mod_cast (show n - 2 ≠ 0 by omega))
  have hg : 0 < gam n := one_div_pos.mpr (sub_pos.mpr (by exact_mod_cast (show 1 < n by omega)))
  have hm := hp i j hij
  rw [hmass, hz, h _ hpair.ge, bet] at hm
  linarith only [hg, hm]

private lemma bad_birth {G : Graph n} (hG : G.Connected) {g : State n → ℝ}
    (hf : g Finset.univ = 1) (hex : ∃ S : State n, 2 ≤ S.card ∧ g S ≠ 1) :
    ∃ S : State n, 2 ≤ S.card ∧ S.card < n ∧
      ∃ i ∈ S, ∃ j ∈ Sᶜ, G.Adj i j ∧ g S ≠ g (insert j S) := by
  let bad := Finset.univ.filter (fun S : State n ↦ 2 ≤ S.card ∧ g S ≠ 1)
  have hbad : bad.Nonempty := by simpa [bad, Finset.Nonempty] using hex
  obtain ⟨S, hs, hm⟩ := Finset.exists_max_image bad Finset.card hbad
  obtain ⟨hc, hg⟩ := (Finset.mem_filter.mp hs).2
  have hu : S ≠ Finset.univ := fun e ↦ hg (e.symm ▸ hf)
  have hn : S ≠ ∅ := Finset.card_pos.mp (by omega) |>.ne_empty
  obtain ⟨i, hi, j, hj, he⟩ := death_edge hG hn hu
  have hj' := Finset.mem_compl.mp hj
  have ht : (insert j S).card = S.card + 1 := Finset.card_insert_of_notMem hj'
  have hlt : S.card < n := by
    simpa using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hu)
  refine ⟨S, hc, hlt, i, hi, j, hj, he.symm, fun h ↦ ?_⟩
  exact (show S.card < (insert j S).card by omega).not_ge
    (hm _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, fun h' ↦ hg (h.trans h')⟩))

private lemma bw_strict_nonneg (hn : 5 ≤ n) (k : ℕ) : 0 ≤ bw n k := by
  have hd : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  unfold bw
  split <;> positivity

private lemma high_cost_nonneg (hn : 5 ≤ n) {g : State n → ℝ} (hg : ∀ S, 0 ≤ g S)
    (S T : State n) : 0 ≤ if 3 ≤ T.card then cost g S T else 0 := by
  split
  · exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ T.card by omega)))
      (divg_nonneg hn (hg S) (hg T))
  · exact le_rfl

private lemma strict_p_nonneg (G : Graph n) (i j : Fin n) : 0 ≤ p G i j := by
  unfold p
  split <;> positivity

/-- Some transition to a state with at least three mutants has positive
divergence. Otherwise a missing edge would violate the pair balance equation. -/
theorem extra_pos (hn : 5 ≤ n) {G : Graph n} (hG : G.Connected) (hne : G ≠ ⊤)
    {g : State n → ℝ} (hg : ∀ S, 0 ≤ g S) (hf : g Finset.univ = 1)
    (hp : ∀ i j : Fin n, i ≠ j → mass G i j * (pairT G g i j + gam n * g {i,j}) =
      (2 - gam n) * g {i,j} - bet n * pairZ g i j) :
    0 < ∑ S, extra G g S := by
  have hnn (S : State n) (i j : Fin n) :=
    add_nonneg
      (mul_nonneg (strict_p_nonneg G i j) (high_cost_nonneg hn hg S (insert j S)))
      (mul_nonneg (strict_p_nonneg ⊤ j i) (high_cost_nonneg hn hg S (S.erase i)))
  have hrow (S : State n) (i : Fin n) :=
    Finset.sum_nonneg (s := Sᶜ) (fun j _ ↦ hnn S i j)
  obtain ⟨S, hs, hlt, i, hi, j, hj, ha, hne'⟩ :=
    bad_birth hG hf (nonconstant_pair_or_triple hn hne hp)
  refine Finset.sum_pos' (fun T _ ↦ mul_nonneg (bw_strict_nonneg hn _)
    (Finset.sum_nonneg (fun l _ ↦ hrow T l))) ⟨S, Finset.mem_univ _, ?_⟩
  have hw : 0 < bw n S.card := by
    have hd : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    rw [bw, ite_eq_right (by omega)]
    positivity
  refine mul_pos hw (Finset.sum_pos' (fun l _ ↦ hrow S l) ⟨i, hi,
    Finset.sum_pos' (fun l _ ↦ hnn S i l) ⟨j, hj, ?_⟩⟩)
  refine add_pos_of_pos_of_nonneg ?_
    (mul_nonneg (strict_p_nonneg ⊤ j i) (high_cost_nonneg hn hg S (S.erase i)))
  have hdeg : 0 < (nbr G i).card :=
    Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
  have hcard : 3 ≤ (insert j S).card := by
    rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp hj)]
    omega
  rw [p, ite_eq_left ha, ite_eq_left hcard, cost]
  exact mul_pos (by positivity) (mul_pos
    (sub_pos.mpr (by exact_mod_cast (show 1 < (insert j S).card by omega)))
    (lt_of_le_of_ne (divg_nonneg hn (hg _) (hg _))
      (fun h ↦ hne' (divg_eq hn (hg _) (hg _) h.symm))))

end Neutral
end

end

/-! ## LayerOne -/

section

noncomputable section
namespace Neutral
open scoped Classical
variable {n : ℕ}

private lemma weight_one (hn : 5 ≤ n) : bw n 1 = ((n : ℝ) - 1) / n := by
  have hf : n.factorial = n * (n - 1).factorial := by
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ n)] using Nat.factorial_succ (n - 1)
  have hf' : 0 < ((n - 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [bw, ite_eq_right (by omega), hf, Nat.cast_mul, Nat.sub_self, Nat.factorial_zero,
    Nat.cast_one, mul_one]
  exact mul_div_mul_right _ _ hf'.ne'

private lemma loss_single (hn : 5 ≤ n) (G : Graph n) {g : State n → ℝ} (h0 : g ∅ = 0)
    (i : Fin n) :
    loss G g {i} = bw n 1 *
      ((∑ j, p G i j * divg n (g {i}) (g {i,j})) - pot n (g {i})) := by
  have hn' : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hs : 0 < sig n := by unfold sig; positivity
  have he : 0 < expo n := by unfold expo; positivity
  have hcost : cost g {i} ∅ = -pot n (g {i}) := by
    simp [cost, divg, h0, pot, der, Real.zero_rpow hs.ne', Real.zero_rpow he.ne']
  have hdeath : (∑ j ∈ ({i} : State n)ᶜ, p (⊤ : Graph n) j i) = 1 := by
    simpa [div_self (sub_ne_zero.mpr hn'.ne')] using cut_death (by omega : 2 ≤ n) {i}
  rw [loss, Finset.card_singleton, Finset.sum_singleton, Finset.sum_add_distrib,
    Finset.erase_singleton, ← Finset.sum_mul, hdeath, one_mul, hcost, sub_eq_add_neg]
  congr 2
  rw [← Finset.sum_compl_add_sum ({i} : State n)
    (fun j ↦ p G i j * divg n (g {i}) (g {i,j}))]
  rw [Finset.sum_singleton, show p G i i = 0 by simp [p], zero_mul, add_zero]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hji : j ≠ i := by simpa using hj
  rw [cost, Finset.card_pair hji, Finset.pair_comm j i]
  norm_num

private lemma pot_single_sum (hn : 5 ≤ n) {g : State n → ℝ}
    (h1 : vmean (fun i : Fin n ↦ g {i}) = 1) :
    (∑ i : Fin n, pot n (g {i})) = (∑ i : Fin n, divg n (g {i}) 1) + n := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  simp only [vmean, av, Finset.card_univ, Fintype.card_fin, div_eq_iff hn0, one_mul] at h1
  simp only [divg, show pot n 1 = 1 by simp [pot], Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, h1, sub_self, mul_zero, sub_zero, sub_add_cancel]

/-- The singleton layer collects the edge divergences and the loss to the empty state. -/
theorem layer_one (hn : 5 ≤ n) {G : Graph n} (_hG : G.Connected) {g : State n → ℝ}
    (h0 : g ∅ = 0) (h1 : vmean (fun i : Fin n ↦ g {i}) = 1) :
    (∑ S : State n, if S.card = 1 then loss G g S else 0) =
      ((n : ℝ) - 1) * (edgeLoss G g - oneLoss g - 1) := by
  have hl : Finset.univ.filter (fun S : State n ↦ S.card = 1) =
      Finset.univ.image (fun i : Fin n ↦ ({i} : State n)) := by
    ext S
    simp [Finset.card_eq_one, eq_comm]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [← Finset.sum_filter, hl, Finset.sum_image Finset.singleton_injective.injOn]
  simp only [loss_single hn G h0, ← Finset.mul_sum, Finset.sum_sub_distrib, pot_single_sum hn h1,
    weight_one hn, edgeLoss, oneLoss, vmean, av, Finset.card_univ, Fintype.card_fin]
  field_simp
  ring

end Neutral
end

end

/-! ## LayerTri -/

section

noncomputable section
namespace Neutral
open scoped Classical
variable {n : ℕ}

/-- On consecutive layers, count each deletion as an insertion. -/
private lemma tri_toggle (k : ℕ) (a : State n → Fin n → ℝ) :
    (∑ S : State n, if S.card = k + 1 then ∑ i ∈ S, a S i else 0) =
      ∑ T : State n, if T.card = k then ∑ i ∈ Tᶜ, a (insert i T) i else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_sigma', Finset.sum_sigma']
  apply Finset.sum_bij' (fun ⟨S, i⟩ _ ↦ ⟨S.erase i, i⟩)
    (fun ⟨T, i⟩ _ ↦ ⟨insert i T, i⟩)
  · rintro ⟨S, i⟩ h
    simp [Finset.insert_erase (Finset.mem_sigma.mp h).2]
  · rintro ⟨T, i⟩ h
    simp [Finset.erase_insert (Finset.mem_compl.mp (Finset.mem_sigma.mp h).2)]
  · rintro ⟨S, i⟩ h
    simp [Finset.insert_erase (Finset.mem_sigma.mp h).2]
  · rintro ⟨S, i⟩ h
    obtain ⟨hc, hi⟩ := Finset.mem_sigma.mp h
    simp [Finset.card_erase_of_mem hi, (Finset.mem_filter.mp hc).2]
  · rintro ⟨T, i⟩ h
    obtain ⟨hc, hi⟩ := Finset.mem_sigma.mp h
    simp [Finset.card_insert_of_notMem (Finset.mem_compl.mp hi), (Finset.mem_filter.mp hc).2]

private lemma tri_pairs (f : State n → ℝ) :
    2 * (∑ S : State n, if S.card = 2 then f S else 0) =
      ∑ i : Fin n, ∑ j ∈ others i, f {i, j} := by
  calc
    _ = ∑ S : State n, if S.card = 1 + 1 then ∑ _i ∈ S, f S else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      by_cases h : S.card = 2 <;> simp [h]
    _ = ∑ T : State n, if T.card = 0 + 1 then
          ∑ _i ∈ T, ∑ j ∈ Tᶜ, f (insert j T) else 0 := by
      rw [tri_toggle]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      by_cases h : T.card = 1 <;> simp [h]
    _ = _ := by
      rw [tri_toggle]
      simp only [Finset.card_eq_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        Finset.compl_empty, Finset.insert_empty]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hc : ({i} : State n)ᶜ = others i := by ext; simp [others]
      rw [hc]
      exact Finset.sum_congr rfl fun j _ ↦ congrArg f (Finset.pair_comm j i)

private lemma tri_mean (hn : 5 ≤ n) (f : Fin n → Fin n → Fin n → ℝ) :
    (∑ i : Fin n, ∑ j ∈ others i, ∑ l ∈ rest i j, f i j l) =
      (n:ℝ) * ((n:ℝ)-1) * ((n:ℝ)-2) * tmean f := by
  have h : (5:ℝ) ≤ n := by exact_mod_cast hn
  have hav (r : ℝ) (hr : 0 < r) (s : State n) (hs : (s.card:ℝ) = r) (z : Fin n → ℝ) :
      r * av s z = ∑ i ∈ s, z i := by
    rw [av, hs, mul_div_cancel₀ _ hr.ne']
  have ho (i : Fin n) : ((others i).card : ℝ) = (n:ℝ) - 1 := by
    rw [others, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin, Nat.cast_sub (by omega), Nat.cast_one]
  unfold tmean pmean vmean
  rw [show (n:ℝ) * ((n:ℝ)-1) * ((n:ℝ)-2) =
        ((n:ℝ)-2) * (((n:ℝ)-1) * n) by ring, mul_assoc, mul_assoc,
      hav n (by linarith) Finset.univ (by simp), Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hav _ (by linarith) _ (ho i), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  symm
  apply hav _ (by linarith)
  rw [rest, Finset.card_erase_of_mem hj, Nat.cast_sub (Finset.card_pos.mpr ⟨j,hj⟩),
    ho, Nat.cast_one]
  ring

theorem triple_double (hn : 5 ≤ n) (g : State n → ℝ) :
    (∑ S : State n, if S.card = 3 then
      (∑ i ∈ S, divg n (g S) (g (S.erase i))) else 0) =
    ((n:ℝ) * ((n:ℝ)-1) * ((n:ℝ)-2) / 2) * triLoss g := by
  have hh := tri_toggle 2 (fun S i ↦ divg n (g S) (g (S.erase i)))
  rw [hh]
  let f (T : State n) := ∑ i ∈ Tᶜ, divg n (g (insert i T)) (g T)
  refine Eq.trans (b := ∑ T : State n, if T.card = 2 then f T else 0) ?_ ?_
  · refine Finset.sum_congr rfl fun T _ ↦ ?_
    split
    · exact Finset.sum_congr rfl fun i hi ↦ by rw [Finset.erase_insert (Finset.mem_compl.mp hi)]
    · rfl
  apply mul_left_cancel₀ (show (2:ℝ) ≠ 0 by norm_num)
  rw [tri_pairs, show 2 * ((n:ℝ) * ((n:ℝ)-1) * ((n:ℝ)-2) / 2 * triLoss g) =
      (n:ℝ) * ((n:ℝ)-1) * ((n:ℝ)-2) * triLoss g by ring, triLoss, ← tri_mean hn]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hc : ({i,j} : State n)ᶜ = rest i j := by ext; simp [rest, others, and_comm]
  unfold f
  rw [hc]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.insert_comm l i, Finset.pair_comm l j]

end Neutral
end

end

/-! ## Layers -/

section

noncomputable section
namespace Neutral
open scoped Classical
variable {n : ℕ}

private lemma layer_three_coeff (hn : 5 ≤ n) :
    bw n 3 * (((n : ℝ)-3) / ((n:ℝ)-1)) *
        ((n:ℝ)*((n:ℝ)-1)*((n:ℝ)-2)/2) = ((n:ℝ)-1)*bet n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  norm_num [bw, bet, gam, show k ≠ 0 by omega, Nat.factorial_succ]
  have hk : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hk' : 0 < (k:ℝ)+3-1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  field_simp
  ring

private lemma layer_remove_zero (G : Graph n) (g : State n → ℝ) (S : State n)
    (hs : S.card = 1) : extra G g S = 0 := by
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i hi ↦
    Finset.sum_eq_zero fun j hj ↦ ?_)
  simp [Finset.card_insert_of_notMem (Finset.mem_compl.mp hj), Finset.card_erase_of_mem hi, hs]

private lemma layer_three_row (hn : 5 ≤ n) (G : Graph n) (g : State n → ℝ) (S : State n)
    (hs : S.card = 3) :
    loss G g S - extra G g S =
      bw n 3 * (((n:ℝ)-3) / ((n:ℝ)-1)) * (∑ i ∈ S, divg n (g S) (g (S.erase i))) := by
  simp only [loss, extra, hs, ← mul_sub, ← Finset.sum_sub_distrib]
  rw [mul_assoc]
  conv_rhs => arg 2; rw [Finset.mul_sum]
  refine congrArg (bw n 3 * ·) (Finset.sum_congr rfl fun i hi ↦ ?_)
  calc
    _ = ∑ _j ∈ Sᶜ, 1 / ((n:ℝ)-1) * divg n (g S) (g (S.erase i)) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hji : j ≠ i := fun e ↦ Finset.mem_compl.mp hj (e.symm ▸ hi)
      norm_num [cost, Finset.card_insert_of_notMem (Finset.mem_compl.mp hj),
        Finset.card_erase_of_mem hi, hs, p_top (show 2 ≤ n by omega) hji]
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_compl, Fintype.card_fin, hs,
        Nat.cast_sub (show 3 ≤ n by omega)]
      simp [div_eq_mul_inv, mul_assoc]

private lemma layer_big (G : Graph n) (g : State n → ℝ) (S : State n)
    (hs : 4 ≤ S.card) : loss G g S = extra G g S := by
  refine congrArg (bw n S.card * ·) (Finset.sum_congr rfl fun i hi ↦
    Finset.sum_congr rfl fun j hj ↦ ?_)
  rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp hj), Finset.card_erase_of_mem hi,
    ite_eq_left (show 3 ≤ S.card + 1 by omega), ite_eq_left (show 3 ≤ S.card - 1 by omega)]

private lemma layer_two (G : Graph n) (g : State n → ℝ) (S : State n)
    (hs : S.card = 2) : loss G g S = extra G g S := by
  refine congrArg (bw n S.card * ·) (Finset.sum_congr rfl fun i hi ↦
    Finset.sum_congr rfl fun j hj ↦ ?_)
  simp [cost, Finset.card_insert_of_notMem (Finset.mem_compl.mp hj), Finset.card_erase_of_mem hi, hs]

private lemma layer_split (hn : 5 ≤ n) (G : Graph n) (g : State n → ℝ) (S : State n) :
    loss G g S = extra G g S + (if S.card = 1 then loss G g S else 0) +
      bw n 3 * (((n:ℝ)-3) / ((n:ℝ)-1)) *
        (if S.card = 3 then (∑ i ∈ S, divg n (g S) (g (S.erase i))) else 0) := by
  by_cases h : S.card = 1
  · simp [layer_remove_zero G g S h, h]
  by_cases h' : S.card = 3
  · simpa only [h', ite_true, show ¬(3 = (1 : ℕ)) by decide, ite_false, add_zero] using
      (sub_eq_iff_eq_add'.mp (layer_three_row hn G g S h'))
  have he : loss G g S = extra G g S := by
    rcases (show S.card = 0 ∨ S.card = 2 ∨ 4 ≤ S.card by omega) with hz|hs|hs
    · simp [Finset.card_eq_zero.mp hz, loss, extra]
    · exact layer_two G g S hs
    · exact layer_big G g S hs
  simp [h,h',he]

theorem layers (hn : 5 ≤ n) {G : Graph n} (hG : G.Connected) {g : State n → ℝ}
    (h0 : g ∅ = 0) (h1 : vmean (fun i : Fin n ↦ g {i}) = 1) :
    (∑ S, loss G g S) = (∑ S, extra G g S) +
      ((n:ℝ)-1) * (edgeLoss G g + bet n * triLoss g - oneLoss g - 1) := by
  rw [Finset.sum_congr rfl (fun S _ ↦ layer_split hn G g S)]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, layer_one hn hG h0 h1,
    triple_double hn g, ← mul_assoc _ _ (triLoss g), layer_three_coeff hn]
  ring


end Neutral
end

end

/-! ## EntMerge -/

section

namespace Neutral
noncomputable section
open scoped Classical
variable {n : ℕ}

/-- A single pair gives the required comparison after averaging over possible third sites. -/
theorem ent_merge (hn : 5 ≤ n) {G : Graph n} {g : State n → ℝ} (hg : ∀ S, 0 ≤ g S)
    (hm : pairM g ≤ 1)
    (hp : ∀ i j : Fin n, i ≠ j → mass G i j * (pairT G g i j + gam n * g {i,j}) =
      (2-gam n) * g {i,j} - bet n * pairZ g i j)
    (hscalar : ∀ {a μ z t W : ℝ}, 0 ≤ a → 0 ≤ μ → 0 ≤ z → 0 ≤ t → 0 ≤ W → μ ≤ 1 →
      W*(t+gam n*a) = (2-gam n)*a - bet n*z →
      delt n * divg n (1+alp n*(a-μ)) 1 ≤
        W * (divg n t a + divg n t 1) + bet n / 2 * (divg n z a + divg n z μ))
    (hone : 2 * oneLoss g ≤
      delt n * pmean (fun i j ↦ divg n (1 + alp n * (g {i,j} - pairM g)) 1))
    (hedge : pmean (fun i j ↦ mass G i j *
      (divg n (pairT G g i j) (g {i,j}) + divg n (pairT G g i j) 1)) ≤
        edgeLoss G g + oneLoss g)
    (htri : pmean (fun i j ↦ divg n (pairZ g i j) (g {i,j}) +
      divg n (pairZ g i j) (pairM g)) ≤ 2 * triLoss g) :
    oneLoss g ≤ edgeLoss G g + bet n * triLoss g := by
  have hn' : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 < (n : ℝ) - 1 := by linarith
  have hb : 0 ≤ bet n / 2 := by
    rw [bet, gam, mul_one_div, div_nonneg_iff]
    exact Or.inl ⟨sub_nonneg.mpr ((div_le_iff₀ hd).mpr (by linarith)), by norm_num⟩
  have hpp : ∀ i j, 0 ≤ p G i j := fun i j ↦ by
    unfold p
    split <;> positivity
  have ht : ∀ i j, 0 ≤ pairT G g i j := fun i j ↦
    div_nonneg (add_nonneg (mul_nonneg (hpp i j) (hg _)) (mul_nonneg (hpp j i) (hg _)))
      (add_nonneg (hpp i j) (hpp j i))
  have hw : ∀ i j, 0 ≤ mass G i j := fun i j ↦
    div_nonneg (mul_nonneg hd.le (add_nonneg (hpp i j) (hpp j i))) (by norm_num)
  have hz : ∀ i j, 0 ≤ pairZ g i j := fun i j ↦ av_nonneg fun _ _ ↦ hg _
  have hμ : 0 ≤ pairM g := av_nonneg fun _ _ ↦ av_nonneg fun _ _ ↦ hg _
  have hmeans := pmean_mono (n := n)
    (fun i j hij ↦ hscalar (hg {i,j}) hμ (hz i j) (ht i j) (hw i j) hm (hp i j hij))
  rw [pmean_mul, pmean_add, pmean_mul] at hmeans
  linarith only [hone, hmeans, hedge, mul_le_mul_of_nonneg_left htri hb]

end
end Neutral

end

/-! ## PowerQuad -/

section

noncomputable section
namespace Neutral

private lemma pow_sig_weighted {n : ℕ} (hn : 5 ≤ n) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 ≤ (sig n * y + (1 - sig n) * x) * x ^ sig n - x * y ^ sig n := by
  have h := tangent (n := n-1) (by omega)
    (Real.rpow_nonneg hx.le (sig n)) (Real.rpow_nonneg hy.le (sig n))
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n), pow_sig_nat hn hx.le, pow_sig_nat hn hy.le,
    Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, sub_add_cancel] at h
  have hs : (x ^ sig n) ^ (n-1) * x ^ sig n = x :=
    (pow_succ _ (n-1)).symm.trans (by rw [Nat.sub_add_cancel (by omega : 1 ≤ n),
      pow_sig_nat hn hx.le])
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  unfold sig
  field_simp
  unfold sig at h hs
  linear_combination (x ^ (1 / (n:ℝ))) * h - ((n:ℝ) * y ^ (1 / (n:ℝ))) * hs

private lemma divg_square {x y X Y s : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hX : 0 < X) (hY : 0 < Y) (h : 0 ≤ (s*y + (1-s)*x)*X - x*Y) (a b : ℝ) :
    0 ≤ X / x * a^2 - 2 * (Y / y) * a*b + (s*(Y/y)+(1-s)*x*(Y/y^2))*b^2 := by
  have hf : 0 < x * X * y^2 := by positivity
  apply nonneg_of_mul_nonneg_right _ hf
  calc
    0 ≤ (X * y * a - x * Y * b)^2 + (x * Y * b^2) * ((s*y + (1-s)*x)*X - x*Y) :=
      add_nonneg (sq_nonneg _) (mul_nonneg (by positivity) h)
    _ = _ := by field_simp; ring

theorem divg_quad {n : ℕ} (hn : 5 ≤ n) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (a b : ℝ) :
    0 ≤ x ^ (sig n - 1) * a^2 - 2*y ^ (sig n - 1)*a*b +
      (sig n * y ^ (sig n - 1) + (1-sig n)*x*y ^ (sig n - 2))*b^2 := by
  rw [Real.rpow_sub_one hx.ne', Real.rpow_sub_one hy.ne', Real.rpow_sub hy, Real.rpow_two]
  exact divg_square hx hy (Real.rpow_pos_of_pos hx _) (Real.rpow_pos_of_pos hy _)
    (pow_sig_weighted hn hx hy) a b

end Neutral
end

end

/-! ## PowerJensen -/

section

noncomputable section
namespace Neutral
open Set Filter Topology
variable {n : ℕ}

private def pjder (n : ℕ) (a b x y : ℝ) : ℝ :=
  expo n * (a * (x ^ sig n - y ^ sig n) - sig n * b * y ^ (sig n - 1) * (x-y))

private def pjquad (n : ℕ) (a b x y : ℝ) : ℝ :=
  expo n * sig n * (x ^ (sig n - 1)*a^2 - 2*y ^ (sig n - 1)*a*b +
    (sig n * y ^ (sig n - 1) + (1-sig n)*x*y ^ (sig n - 2))*b^2)

private lemma pjfirst {a b t : ℝ} {X Y : ℝ → ℝ} (hX : HasDerivAt X a t)
    (hY : HasDerivAt Y b t) (hx : 0 < X t) (hy : 0 < Y t) :
    HasDerivAt (fun u ↦ divg n (X u) (Y u)) (pjder n a b (X t) (Y t)) t := by
  refine (((hX.rpow_const (p := expo n) (.inl hx.ne')).fun_sub
    (hY.rpow_const (p := expo n) (.inl hy.ne'))).fun_sub
      (((hY.rpow_const (p := sig n) (.inl hy.ne')).const_mul (expo n)).fun_mul
        (hX.fun_sub hY))).congr_deriv ?_
  simp only [pjder, show expo n - 1 = sig n by unfold expo; ring]
  ring

private lemma pjsecond {a b t : ℝ} {X Y : ℝ → ℝ} (hX : HasDerivAt X a t)
    (hY : HasDerivAt Y b t) (hx : 0 < X t) (hy : 0 < Y t) :
    HasDerivAt (fun u ↦ pjder n a b (X u) (Y u)) (pjquad n a b (X t) (Y t)) t := by
  refine (((((hX.rpow_const (p := sig n) (.inl hx.ne')).fun_sub
    (hY.rpow_const (p := sig n) (.inl hy.ne'))).const_mul a).fun_sub
      (((hY.rpow_const (p := sig n - 1) (.inl hy.ne')).const_mul (sig n * b)).fun_mul
        (hX.fun_sub hY))).const_mul (expo n)).congr_deriv ?_
  have hr : Y t ^ (sig n - 1) = Y t ^ (sig n - 2) * Y t := by
    simpa only [show sig n - 2 + 1 = sig n - 1 by ring] using
      Real.rpow_add_one hy.ne' (sig n - 2)
  simp only [pjquad, show sig n - 1 - 1 = sig n - 2 by ring, hr]
  ring

private lemma pjpos {x y t : ℝ} (hx : 0 < x) (hy : 0 < y) (ht : t ∈ Icc (0:ℝ) 1) :
    0 < x + t * (y-x) :=
  lt_of_lt_of_le (lt_min hx hy) (by
    rcases le_total x y with h|h
    · rw [min_eq_left h]
      exact le_add_of_nonneg_right (mul_nonneg ht.1 (sub_nonneg.mpr h))
    · rw [min_eq_right h]
      linarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr h)])

private lemma pjline (_hn : 5 ≤ n) {x y u v : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hu : 0 < u) (hv : 0 < v)
    (hquad : ∀ {r s : ℝ}, 0 < r → 0 < s → ∀ a b, 0 ≤ pjquad n a b r s) :
    ConvexOn ℝ (Icc (0:ℝ) 1) (fun t ↦ divg n (x+t*(y-x)) (u+t*(v-u))) := by
  let X := fun t : ℝ ↦ x+t*(y-x)
  let Y := fun t : ℝ ↦ u+t*(v-u)
  have hX (t : ℝ) : HasDerivAt X (y-x) t := by
    simpa [X] using (((hasDerivAt_id' t).mul_const (y-x)).const_add x)
  have hY (t : ℝ) : HasDerivAt Y (v-u) t := by
    simpa [Y] using (((hasDerivAt_id' t).mul_const (v-u)).const_add u)
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
    (f' := fun t ↦ pjder n (y-x) (v-u) (X t) (Y t))
    (f'' := fun t ↦ pjquad n (y-x) (v-u) (X t) (Y t))
    (fun t ht ↦ (pjfirst (n := n) (hX t) (hY t) (pjpos hx hy ht) (pjpos hu hv ht)).continuousAt.continuousWithinAt)
    (fun t ht ↦ (pjfirst (n := n) (hX t) (hY t) (pjpos hx hy (interior_subset ht))
      (pjpos hu hv (interior_subset ht))).hasDerivWithinAt)
    (fun t ht ↦ (pjsecond (n := n) (hX t) (hY t) (pjpos hx hy (interior_subset ht))
      (pjpos hu hv (interior_subset ht))).hasDerivWithinAt)
    (fun t ht ↦ hquad (pjpos hx hy (interior_subset ht)) (pjpos hu hv (interior_subset ht)) _ _)

private lemma pjmixpos (hn : 5 ≤ n) {a b x y u v : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    (hx : 0 < x) (hy : 0 < y) (hu : 0 < u) (hv : 0 < v)
    (hquad : ∀ {r s : ℝ}, 0 < r → 0 < s → ∀ a b, 0 ≤ pjquad n a b r s) :
    divg n (a*x+b*y) (a*u+b*v) ≤ a*divg n x u + b*divg n y v := by
  have H := (pjline hn hx hy hu hv hquad).2 (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) ha hb hab
  simpa only [smul_eq_mul, zero_mul, mul_zero, zero_add, mul_one, one_mul, add_zero, show x+(y-x)=y by ring, show u+(v-u)=v by ring,
    show x + b * (y - x) = a*x + b*y by linear_combination -x * hab,
    show u + b * (v - u) = a*u + b*v by linear_combination -u * hab] using H

private lemma pjcont {X Y : ℝ → ℝ} (hX : Continuous X) (hY : Continuous Y) :
    Continuous (fun t ↦ divg n (X t) (Y t)) :=
  ((hX.rpow_const (p := expo n) (fun _ ↦ .inr (by unfold expo sig; positivity))).sub
    (hY.rpow_const (p := expo n) (fun _ ↦ .inr (by unfold expo sig; positivity)))).sub
      ((continuous_const.mul (hY.rpow_const (p := sig n)
        (fun _ ↦ .inr (by unfold sig; positivity)))).mul (hX.sub hY))

theorem divg_mix (hn : 5 ≤ n) {a b x y u v : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    divg n (a*x+b*y) (a*u+b*v) ≤ a*divg n x u + b*divg n y v := by
  have hquad : ∀ {r s : ℝ}, 0 < r → 0 < s → ∀ a b, 0 ≤ pjquad n a b r s :=
    fun hr hs a b ↦ mul_nonneg (by unfold expo sig; positivity : 0 ≤ expo n * sig n)
      (divg_quad hn hr hs a b)
  have lhs : Continuous (fun t : ℝ ↦ divg n (a*(x+t)+b*(y+t)) (a*(u+t)+b*(v+t))) :=
    pjcont (by fun_prop) (by fun_prop)
  have rhs : Continuous (fun t : ℝ ↦ a*divg n (x+t) (u+t) + b*divg n (y+t) (v+t)) :=
    (continuous_const.mul (pjcont (by fun_prop) (by fun_prop))).add
      (continuous_const.mul (pjcont (by fun_prop) (by fun_prop)))
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, divg n (a*(x+t)+b*(y+t)) (a*(u+t)+b*(v+t))
        ≤ a*divg n (x+t) (u+t) + b*divg n (y+t) (v+t) :=
    eventually_nhdsWithin_of_forall fun t ht ↦ pjmixpos hn ha hb hab
      (add_pos_of_nonneg_of_pos hx ht) (add_pos_of_nonneg_of_pos hy ht)
      (add_pos_of_nonneg_of_pos hu ht) (add_pos_of_nonneg_of_pos hv ht) hquad
  simpa only [add_zero] using le_of_tendsto_of_tendsto
    ((lhs.tendsto 0).mono_left nhdsWithin_le_nhds)
    ((rhs.tendsto 0).mono_left nhdsWithin_le_nhds) he

theorem divg_av (hn : 5 ≤ n) {α : Type*} {s : Finset α}
    (hs : s.Nonempty) {f g : α → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) (hg : ∀ i ∈ s, 0 ≤ g i) :
    divg n (av s f) (av s g) ≤ av s (fun i ↦ divg n (f i) (g i)) := by
  have hc : ConvexOn ℝ ((Ici (0:ℝ)) ×ˢ (Ici (0:ℝ))) (fun p ↦ divg n p.1 p.2) :=
    ⟨(convex_Ici _).prod (convex_Ici _), fun p hp q hq a b ha hb hab ↦
      divg_mix hn ha hb hab hp.1 hq.1 hp.2 hq.2⟩
  have hpos : 0 < (s.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hs)
  have hsum : ∑ _i ∈ s, (s.card : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hpos.ne']
  have H := hc.map_sum_le (p := fun i ↦ (f i, g i))
    (fun i (_ : i ∈ s) ↦ (inv_pos.mpr hpos).le) hsum (fun i hi ↦ ⟨hf i hi, hg i hi⟩)
  simpa only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    ← Finset.mul_sum, av, div_eq_inv_mul] using H
end Neutral
end

end

/-! ## EntPairs -/

section

noncomputable section
namespace Neutral

variable {α : Type*} [DecidableEq α] {n : ℕ} {s : Finset α}

lemma av_erase_avg (hs : 2 ≤ s.card) (A : α → ℝ) {i : α} (hi : i ∈ s) :
    ((s.card:ℝ) - 1) * av (s.erase i) A = (s.card:ℝ) * av s A - A i := by
  rw [av, av, Finset.card_erase_of_mem hi, Nat.cast_sub (by omega), Nat.cast_one]
  rw [mul_div_cancel₀ _ (by norm_cast; omega : (s.card:ℝ) ≠ 0)]
  rw [mul_div_cancel₀ _ (sub_ne_zero.mpr (by exact_mod_cast (show s.card ≠ 1 by omega)) :
    (s.card:ℝ)-1 ≠ 0), Finset.sum_erase_eq_sub hi]

private lemma ent_pairs_swap (s : Finset α) (f : α → α → ℝ) :
    av s (fun i ↦ av (s.erase i) (f i)) =
      av s (fun j ↦ av (s.erase j) (fun i ↦ f i j)) := by
  simp only [av, Finset.sum_div]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  apply Finset.sum_bij' (fun ⟨i, j⟩ _ ↦ ⟨j, i⟩) (fun ⟨i, j⟩ _ ↦ ⟨j, i⟩)
  all_goals
    rintro ⟨i, j⟩ h
    obtain ⟨hi, hj⟩ := Finset.mem_sigma.mp h
    obtain ⟨hne, hj⟩ := Finset.mem_erase.mp hj
    simp [hi, hj, Ne.symm hne, Finset.card_erase_of_mem hi, Finset.card_erase_of_mem hj]

private lemma ent_pairs_der_mono (n : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    der n x ≤ der n y :=
  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx hxy (by unfold sig; positivity))
    (by unfold expo sig; positivity)

private lemma ent_pairs_far (hn : 5 ≤ n) {a m y c : ℝ}
    (hm : 0 ≤ m) (hy : 0 ≤ y) (hc : 0 < c) (he : c * y = (c+1)*m - a) :
    divg n a m ≤ divg n a y := by
  have hm' := divg_nonneg hn hm hy
  have hd : 0 ≤ (der n m - der n y) * (a - m) := by
    rw [show a - m = c * (m - y) by linarith]
    rcases le_total y m with h | h
    · exact mul_nonneg (sub_nonneg.mpr (ent_pairs_der_mono n hy h))
        (mul_nonneg hc.le (sub_nonneg.mpr h))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (ent_pairs_der_mono n hm h))
        (mul_nonpos_of_nonneg_of_nonpos hc.le (sub_nonpos.mpr h))
  unfold divg at hm' ⊢
  linarith only [hd, hm']

theorem pairs_first (hn : 5 ≤ n)
    (hs : 2 ≤ s.card) (f : α → α → ℝ) (A : α → ℝ)
    (hf : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 0 ≤ f i j)
    (hsym : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i j = f j i)
    (hA : ∀ i ∈ s, A i = av (s.erase i) (f i)) :
    av s (fun i ↦ divg n (A i) (av (s.erase i) A)) ≤
      av s (fun i ↦ av (s.erase i) (fun j ↦ pot n (f i j))) - av s (fun i ↦ pot n (A i)) := by
  have hpos (i) (hi : i ∈ s) : (s.erase i).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hi]
    omega
  have hfold (i) (hi : i ∈ s) (j) (hj : j ∈ s.erase i) : 0 ≤ f i j :=
    hf i hi j (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1.symm
  have hnn (i) (hi : i ∈ s) : 0 ≤ A i := (hA i hi).symm ▸ av_nonneg (hfold i hi)
  calc
    _ ≤ av s (fun i ↦ av (s.erase i) (fun j ↦ divg n (f i j) (A j))) := by
      refine av_mono fun i hi ↦ ?_
      rw [hA i hi]
      exact divg_av hn (hpos i hi) (hfold i hi) (fun j hj ↦ hnn j (Finset.mem_erase.mp hj).2)
    _ = _ := by
      rw [ent_pairs_swap s (fun i j ↦ divg n (f i j) (A j)), ← av_sub]
      refine av_congr fun i hi ↦ ?_
      have hf' : av (s.erase i) (fun j ↦ divg n (f j i) (A i)) =
          av (s.erase i) (fun j ↦ divg n (f i j) (A i)) :=
        av_congr fun j hj ↦ by
          rw [hsym j (Finset.mem_erase.mp hj).2 i hi (Finset.mem_erase.mp hj).1]
      rw [hf', av_divg (hpos i hi) (f i), ← hA i hi]
      simp [divg]

theorem pairs_second (hn : 5 ≤ n) (hs : 2 ≤ s.card) (A : α → ℝ)
    (hA : ∀ i ∈ s, 0 ≤ A i) :
    av s (fun i ↦ pot n (A i)) - pot n (av s A) ≤
      av s (fun i ↦ divg n (A i) (av (s.erase i) A)) := by
  have hall : s.Nonempty := Finset.card_pos.mp (by omega)
  have hcard : 1 < (s.card:ℝ) := by exact_mod_cast hs
  calc
    _ = av s (fun i ↦ divg n (A i) (av s A)) := by
      rw [av_divg hall A]
      simp [divg]
    _ ≤ _ := av_mono fun i hi ↦ ent_pairs_far hn (av_nonneg hA)
      (av_nonneg fun j hj ↦ hA j (Finset.mem_erase.mp hj).2)
      (sub_pos.mpr hcard) (by rw [sub_add_cancel]; exact av_erase_avg hs A hi)

end Neutral
end

end

/-! ## EntStrong -/

section

noncomputable section
namespace Neutral
open Set

private lemma estrong_compare {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hd : ∀ x ∈ Icc a b, f' x ≤ 0) : f b ≤ f a :=
  (antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
    (fun x hx ↦ (h x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (h x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx ↦ hd x (interior_subset hx))) (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab

private lemma estrong_log {a : ℝ} (ha : 1/2 ≤ a) (ha' : a ≤ 1) :
    -(1-a) - (1-a)^2/2 - 2*(1-a)^3/3 ≤ Real.log a := by
  let f := fun x : ℝ ↦ Real.log x + (1-x) + (1-x)^2/2 + 2*(1-x)^3/3
  let d := fun x : ℝ ↦ x⁻¹ - 1 - (1-x) - 2*(1-x)^2
  have hd (x : ℝ) (hx : x ∈ Icc a 1) : HasDerivAt f (d x) x :=
    let h := (hasDerivAt_id' x).const_sub 1
    ((((Real.hasDerivAt_log (by linarith [hx.1] : x ≠ 0)).add h).add
      ((h.pow 2).div_const 2)).add (((h.pow 3).const_mul 2).div_const 3)).congr_deriv
      (by simp [d]; ring)
  exact
    have dd (x : ℝ) (hx : x ∈ Icc a 1) : d x ≤ 0 :=
      have hp : 0 < x := by linarith [hx.1]
      nonpos_of_mul_nonpos_right
        (show x * d x ≤ 0 by
          rw [show x * d x = (1-x)^2 * (1 - 2*x) by
            unfold d
            field_simp]
          exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith [hx.1])) hp
    have hc := estrong_compare ha' hd dd
    by simp [f] at hc; linarith

private lemma estrong_small {a s : ℝ} (ha : 1/2 ≤ a) (ha' : a ≤ 1) (hs : 0 ≤ s) :
    a ^ (1+s) - 1 - (1+s) * (a-1) ≤ (5/8) * (1+s)*s*(a-1)^2 := by
  let f := fun x : ℝ ↦
    (1+s)*s*((1-x)^2/2 + (1-x)^3/6 + (1-x)^4/6) - (x^(1+s)-1-(1+s)*(x-1))
  let d := fun x : ℝ ↦
    (1+s)*s*(-(1-x) - (1-x)^2/2 - 2*(1-x)^3/3) - (1+s)*(x^s-1)
  have hd (x : ℝ) (hx : x ∈ Icc a 1) : HasDerivAt f (d x) x :=
    let h := (hasDerivAt_id' x).const_sub 1
    ((((((h.pow 2).div_const 2).add ((h.pow 3).div_const 6)).add
        ((h.pow 4).div_const 6)).const_mul ((1+s)*s)).sub
        (((Real.hasDerivAt_rpow_const (p := 1+s)
          (Or.inr (le_add_of_nonneg_right hs))).sub_const 1).sub
          (((hasDerivAt_id' x).sub_const 1).const_mul (1+s)))).congr_deriv
        (by simp [d]; ring)
  exact
    have dd (x : ℝ) (hx : x ∈ Icc a 1) : d x ≤ 0 :=
      sub_nonpos.mpr (by
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ 1+s)
        rw [Real.rpow_def_of_pos (by linarith [hx.1] : 0 < x)]
        linarith only [Real.add_one_le_exp (Real.log x * s),
          mul_le_mul_of_nonneg_left (estrong_log (ha.trans hx.1) hx.2) hs])
    have hc := estrong_compare ha' hd dd
    have cap : (1-a)^2/2 + (1-a)^3/6 + (1-a)^4/6 ≤ (5/8)*(a-1)^2 := by
      have h : 0 ≤ 1-a := sub_nonneg.mpr ha'
      have h' : 1-a ≤ 1/2 := by linarith
      have h'' : (1-a)^2 ≤ (1/2:ℝ)^2 := pow_le_pow_left₀ h h' 2
      linarith only [mul_le_mul_of_nonneg_left h' (sq_nonneg (1-a)),
        mul_le_mul_of_nonneg_left h'' (sq_nonneg (1-a))]
    by
      simp [f] at hc
      linarith only [hc, mul_le_mul_of_nonneg_left cap (by positivity : 0 ≤ (1+s)*s)]

private lemma estrong_tangent {s x : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (hx : 0 ≤ x) :
    x ^ s ≤ 1 + s*(x-1) :=
  by simpa only [show 1 + (x-1) = x by ring] using
    rpow_one_add_le_one_add_mul_self (show -1 ≤ x-1 by linarith) hs hs'

private lemma estrong_large {a s : ℝ} (ha : 1 ≤ a) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    a ^ (1+s) - 1 - (1+s) * (a-1) ≤ (5/8) * (1+s)*s*(a-1)^2 := by
  let f := fun x : ℝ ↦ x^(1+s)-1-(1+s)*(x-1) - (1+s)*s*(x-1)^2/2
  let d := fun x : ℝ ↦ (1+s)*(x^s-1) - (1+s)*s*(x-1)
  have hd (x : ℝ) (_hx : x ∈ Icc 1 a) : HasDerivAt f (d x) x :=
    let h := (hasDerivAt_id' x).sub_const 1
    ((((Real.hasDerivAt_rpow_const (p := 1+s)
        (Or.inr (le_add_of_nonneg_right hs))).sub_const 1).sub
        (h.const_mul (1+s))).sub (((h.pow 2).const_mul ((1+s)*s)).div_const 2)).congr_deriv
        (by simp [d]; ring)
  exact
    have dd (x : ℝ) (hx : x ∈ Icc 1 a) : d x ≤ 0 :=
      by
        unfold d
        linarith only [mul_le_mul_of_nonneg_left (estrong_tangent hs hs' (zero_le_one.trans hx.1))
          (by positivity : 0 ≤ 1+s)]
    have hc := estrong_compare ha hd dd
    by
      simp [f] at hc
      linarith only [hc, show 0 ≤ (1+s)*s*(a-1)^2 by positivity]

private lemma estrong_first {a y s g : ℝ} (ha : 1/2 ≤ a) (hy : 0 ≤ y)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (hg : 0 ≤ g) (hg' : g ≤ 1/4)
    (he : y = 1 - g * (a-1)) :
    (8/9) * s*g*(a-1)^2 ≤ (1 - y^s)*(a-1) := by
  rcases le_total 1 a with ha1 | ha1
  · have hb : s*g*(a-1) ≤ 1 - y^s := by
      linarith only [estrong_tangent hs hs' hy, congrArg (fun z ↦ s*z) he]
    linarith only [mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr ha1),
      show 0 ≤ s*g*(a-1)^2 by positivity]
  · have hy1 : 1 ≤ y := by
      linarith only [he, mul_nonpos_of_nonneg_of_nonpos hg (sub_nonpos.mpr ha1)]
    have hy' : y ≤ 9/8 := by
      nlinarith [mul_le_mul_of_nonneg_left ha hg]
    have hyp := zero_lt_one.trans_le hy1
    have hlog : (8/9)*(y-1) ≤ Real.log y :=
      calc
        _ ≤ 1 - y⁻¹ := by
          apply (mul_le_mul_iff_right₀ hyp).mp
          rw [mul_sub y 1, mul_inv_cancel₀ hyp.ne']
          linarith only [mul_le_mul_of_nonneg_right hy' (sub_nonneg.mpr hy1)]
        _ ≤ _ := Real.one_sub_inv_le_log_of_pos hyp
    have hb : (8/9)*s*g*(a-1) ≥ 1 - y^s := by
      rw [Real.rpow_def_of_pos hyp]
      linarith only [Real.add_one_le_exp (Real.log y*s), mul_le_mul_of_nonneg_right hlog hs,
        congrArg (fun z ↦ s*z) he]
    linarith only [mul_le_mul_of_nonpos_right hb (sub_nonpos.mpr ha1)]

/-- Quantitative increase in divergence when the second argument is the
mean over the other vertices in a population with overall mean one. -/
theorem divg_strong {n : ℕ} (hn : 5 ≤ n) {A Y : ℝ} (ha : 1/2 ≤ A) (hy : 0 ≤ Y)
    (he : Y = 1 - gam n * (A-1)) :
    (1 + 7 * gam n / 5) * divg n A 1 ≤ divg n A Y := by
  have hn' : (5:ℝ) ≤ n := by exact_mod_cast hn
  have hs : 0 ≤ sig n := by unfold sig; positivity
  have hs' : sig n ≤ 1 := by
    rw [sig, div_le_iff₀ (by linarith : 0 < (n:ℝ))]
    linarith
  have hg : 0 ≤ gam n := (one_div_pos.mpr (by linarith : 0 < (n:ℝ)-1)).le
  have hg' : gam n ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have htop : divg n A 1 ≤ (5/8) * (1+sig n) * sig n * (A-1)^2 := by
    simp only [divg, pot, der, expo, Real.one_rpow, mul_one]
    exact (le_total A 1).elim (fun h ↦ estrong_small ha h hs)
      (fun h ↦ estrong_large h hs hs')
  have hlow : divg n A 1 + (1+sig n) * ((8/9)*sig n*gam n*(A-1)^2)
      ≤ divg n A Y := by
    have hpos := divg_nonneg hn (show (0:ℝ) ≤ 1 by norm_num) hy
    have hstep := mul_le_mul_of_nonneg_left (estrong_first ha hy hs hs' hg hg' he)
      (by positivity : 0 ≤ 1+sig n)
    simp only [divg, der, expo, Real.one_rpow, mul_one] at hpos ⊢
    linarith only [hpos, hstep]
  linarith only [hlow, mul_le_mul_of_nonneg_left htop hg,
    show 0 ≤ (1+sig n)*sig n*gam n*(A-1)^2 by positivity]

end Neutral
end

end

/-! ## EntOne -/

section

namespace Neutral

noncomputable section
open scoped Classical
variable {n : ℕ}

theorem ent_one
    (hn : 5 ≤ n) {g : State n → ℝ} (hg : ∀ S, 0 ≤ g S)
    (h1 : vmean (fun i : Fin n ↦ g {i}) = 1) (hm : pairM g ≤ 1)
    (hs : ∀ i : Fin n, g {i} = 1 + alp n * (av (others i) (fun j ↦ g {i,j}) - pairM g)) :
    2 * oneLoss g ≤ delt n * pmean (fun i j ↦ divg n (1 + alp n * (g {i,j} - pairM g)) 1) := by
  let X (i j : Fin n) := 1 + alp n * (g {i,j} - pairM g)
  have hn' : (5:ℝ) ≤ n := by exact_mod_cast hn
  have hcard : 2 ≤ (Finset.univ : State n).card := by
    simpa using (show 2 ≤ n by omega)
  have hne (i : Fin n) : (others i).Nonempty := by
    simpa only [Finset.nonempty_iff_ne_empty, Ne, ← Finset.card_eq_zero, others,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] using
      (show ¬ n-1 = 0 by omega)
  have hG : 0 ≤ gam n ∧ gam n ≤ 1 := by
    exact ⟨div_nonneg zero_le_one (by linarith), (div_le_iff₀ (by linarith : (0:ℝ)<n-1)).mpr
      (by linarith)⟩
  have ha : 0 ≤ alp n ∧ alp n ≤ 1/2 := by
    unfold alp
    constructor <;> linarith [hG.1,hG.2]
  have hx (i j : Fin n) : 1/2 ≤ X i j := by
    unfold X
    linarith [ha.2,mul_nonneg ha.1 (show 0 ≤ g {i,j} - pairM g + 1 by linarith [hg {i,j}])]
  have hrow (i : Fin n) : g {i} = av (others i) (X i) := by
    simp only [X, av_add, av_const (hne i), av_mul, av_sub, ← hs i]
  have hi (i : Fin n) : 1/2 ≤ g {i} := by
    simpa only [av_const (hne i), ← hrow i] using
      (av_mono (s := others i) (f := fun _ ↦ (1:ℝ)/2) (g := X i) (fun j _ ↦ hx i j))
  have hp := pairs_first hn hcard X (fun i ↦ g {i})
    (fun i _ j _ _ ↦ le_trans (by norm_num : (0:ℝ) ≤ 1 / 2) (hx i j))
    (fun i _ j _ _ ↦ by simp only [X, Finset.pair_comm i j]) (fun i _ ↦ hrow i)
  have hav (i : Fin n) :
      av (others i) (fun j ↦ g {j}) = 1 - gam n * (g {i} - 1) := by
    have hu := av_erase_avg hcard (fun j ↦ g {j}) (Finset.mem_univ i)
    unfold vmean at h1
    simp only [Finset.card_univ, Fintype.card_fin, h1, mul_one] at hu
    unfold gam others
    have hn0 : (n:ℝ)-1 ≠ 0 := by linarith
    apply mul_left_cancel₀ hn0
    rw [hu, mul_sub, ← mul_assoc, mul_div_cancel₀ _ hn0]
    ring
  have hstrong (i : Fin n) : (1 + 7 * gam n / 5) * divg n (g {i}) 1 ≤
      divg n (g {i}) (av (others i) (fun j ↦ g {j})) :=
    divg_strong hn (hi i) (av_nonneg (fun j _ ↦ hg {j})) (hav i)
  have hle := le_trans (av_mono (s := Finset.univ) (fun i _ ↦ hstrong i)) hp
  rw [av_mul] at hle
  have hrowD (i : Fin n) : av (others i) (fun j ↦ divg n (X i j) 1) =
      av (others i) (fun j ↦ pot n (X i j)) - pot n (g {i}) + divg n (g {i}) 1 := by
    rw [av_divg (hne i), ← hrow i]
  change 2 * av Finset.univ (fun i : Fin n ↦ divg n (g {i}) 1) ≤
    (2 / (2 + 7 * gam n / 5)) * av Finset.univ (fun i ↦ av (others i) (fun j ↦ divg n (X i j) 1))
  simp only [hrowD, av_add, av_sub]
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith [hG.1] : (0 : ℝ) < 2 + 7 * gam n / 5)]
  unfold others
  linarith only [hle]
end
end Neutral

end

/-! ## EntEdge -/

section

namespace Neutral
open scoped Classical
noncomputable section
variable {n : ℕ}

/-- Symmetrization converts a mean over ordered pairs to a sum over outgoing
edges, with the uniformly selected parent distributed over vertices. -/
private theorem edge_symm (hn : 5 ≤ n) (f : Fin n → Fin n → ℝ) (hz : ∀ i, f i i = 0) :
    pmean (fun i j ↦ ((n : ℝ) - 1) / 2 * (f i j + f j i)) =
      vmean (fun i ↦ ∑ j, f i j) := by
  have row (i : Fin n) :
      av (others i) (fun j ↦ ((n : ℝ) - 1) / 2 * (f i j + f j i)) =
        (∑ j, (f i j + f j i)) / 2 := by
    rw [others, av, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin, Nat.cast_sub (by omega), Nat.cast_one, ← Finset.mul_sum,
      ← Finset.add_sum_erase Finset.univ (fun j ↦ f i j + f j i) (Finset.mem_univ i), hz i]
    have hpos : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    field_simp
    ring
  simp only [pmean, row]
  simp only [vmean, av, Finset.sum_add_distrib, ← Finset.sum_div]
  rw [Finset.sum_comm (f := fun i j ↦ f j i)]
  ring

/-- The two orientations have the same target. The linear terms in their
tangent lines cancel at their weighted mean. -/
private theorem edge_mix {a b x y t u : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ht : t = (a * x + b * y)/(a+b)) (hn : 5 ≤ n) :
    (a+b) * divg n t u ≤ a * divg n x u + b * divg n y u := by
  have ht0 : 0 ≤ t := ht.symm ▸ div_nonneg
    (add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)) (add_nonneg ha hb)
  have hmean : (a+b) * t = a*x + b*y := by
    rcases eq_or_lt_of_le (add_nonneg ha hb) with h | h
    · rw [show a=0 by linarith, show b=0 by linarith]
      simp
    · rw [ht, mul_div_cancel₀ _ h.ne']
  have hbalance :
      a * divg n x u + b * divg n y u - (a+b) * divg n t u =
        a * divg n x t + b * divg n y t := by
    unfold divg
    linear_combination (der n u - der n t) * hmean
  exact sub_nonneg.mp <| hbalance.symm ▸ add_nonneg
    (mul_nonneg ha (divg_nonneg hn hx ht0)) (mul_nonneg hb (divg_nonneg hn hy ht0))

theorem ent_edge (hn : 5 ≤ n) {G : Graph n} (hG : G.Connected)
    {g : State n → ℝ} (hg : ∀ S, 0 ≤ g S) :
    pmean (fun i j ↦ mass G i j *
      (divg n (pairT G g i j) (g {i,j}) + divg n (pairT G g i j) 1)) ≤
      edgeLoss G g + oneLoss g := by
  let f (i j : Fin n) :=
    p G i j * divg n (g {i}) (g {i,j}) + p G i j * divg n (g {i}) 1
  have hrow (i : Fin n) :
      (∑ j, f i j) = (∑ j, p G i j * divg n (g {i}) (g {i,j})) + divg n (g {i}) 1 := by
    simp only [f, Finset.sum_add_distrib, ← Finset.sum_mul, p_row (by omega) hG, one_mul]
  have hp (i j : Fin n) : 0 ≤ p G i j := by
    unfold p
    split <;> positivity
  calc
    _ ≤ pmean (fun i j ↦ ((n : ℝ) - 1) / 2 * (f i j + f j i)) := by
      apply pmean_mono
      intro i j _
      have ht : pairT G g i j = (p G i j * g {i} + p G j i * g {j})/(p G i j+p G j i) := rfl
      have hmix (u : ℝ) := edge_mix (u := u) (hp i j) (hp j i) (hg _) (hg _) ht hn
      have hscale : 0 ≤ ((n : ℝ) - 1) / 2 := by
        have : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
        exact div_nonneg (sub_nonneg.mpr this) (by norm_num)
      rw [mass, show ((n:ℝ)-1)*(p G i j+p G j i)/2 =
        ((n:ℝ)-1)/2 * (p G i j+p G j i) by ring, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hscale
      simp only [f, show ({j,i} : State n) = {i,j} by exact Finset.pair_comm _ _]
      linarith only [hmix (g {i,j}), hmix 1]
    _ = _ := by
      rw [edge_symm hn f (fun i ↦ by simp [f,p])]
      simp only [hrow, vmean, av_add, edgeLoss, oneLoss]

end
end Neutral

end

/-! ## EntTriple -/

section

noncomputable section
namespace Neutral
open scoped Classical

variable {n : ℕ}

private lemma et_all (hn : 5 ≤ n) : 2 ≤ (Finset.univ : State n).card := by
  simpa using (show 2 ≤ n by omega)

private lemma et_other (hn : 5 ≤ n) (i : Fin n) : 2 ≤ (others i).card := by
  simp only [others, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  omega

private lemma et_rest (hn : 5 ≤ n) {i j : Fin n} (hj : j ∈ others i) :
    (rest i j).Nonempty := by
  rw [← Finset.card_pos, rest, Finset.card_erase_of_mem hj]
  have := et_other hn i
  omega

private lemma et_zsym (g : State n → ℝ) (i j : Fin n) : pairZ g i j = pairZ g j i := by
  unfold pairZ rest others
  rw [Finset.erase_right_comm]
  simp_rw [Finset.insert_comm i j]

/-- Revealing the third site of an ordered sample gives at least half the information
already revealed by the pair. Use this to compare the two pair divergences to the
mean divergence along the deletion of the third site. -/
theorem ent_triple {n : ℕ} (hn : 5 ≤ n) {g : State n → ℝ} (hg : ∀ S, 0 ≤ g S) :
    pmean (fun i j ↦ divg n (pairZ g i j) (g {i,j}) + divg n (pairZ g i j) (pairM g)) ≤
    2 * triLoss g := by
  let A (i : Fin n) := av (others i) (pairZ g i)
  have hs (i : Fin n) : (others i).Nonempty := Finset.card_pos.mp (by have := et_other hn i; omega)
  have hu : (Finset.univ : State n).Nonempty := Finset.card_pos.mp (by have := et_all hn; omega)
  have hZ (i j : Fin n) : 0 ≤ pairZ g i j := av_nonneg fun _ _ ↦ hg _
  have hA (i : Fin n) : 0 ≤ A i := av_nonneg fun j _ ↦ hZ i j
  -- Compare successive increments by first conditioning on one site and then two.
  have hP : vmean (fun i ↦ pot n (A i)) - pot n (pmean (pairZ g)) ≤
      pmean (fun i j ↦ pot n (pairZ g i j)) - vmean (fun i ↦ pot n (A i)) :=
    (pairs_second hn (et_all hn) A (fun i _ ↦ hA i)).trans
      (pairs_first hn (et_all hn) (pairZ g) A (fun i _ j _ _ ↦ hZ i j)
        (fun i _ j _ _ ↦ et_zsym g i j) (fun _ _ ↦ rfl))
  have hT (i : Fin n) :
      av (others i) (fun j ↦ pot n (pairZ g i j)) - pot n (A i) ≤
      av (others i) (fun j ↦ av (rest i j) (fun l ↦ pot n (g {i,j,l}))) -
        av (others i) (fun j ↦ pot n (pairZ g i j)) :=
    (pairs_second hn (et_other hn i) (pairZ g i) (fun j _ ↦ hZ i j)).trans
      (pairs_first hn (et_other hn i) (fun j l ↦ g {i,j,l}) (pairZ g i) (fun _ _ _ _ _ ↦ hg _)
        (fun j _ l _ _ ↦ by rw [Finset.pair_comm j l]) (fun _ _ ↦ rfl))
  have hT' : pmean (fun i j ↦ pot n (pairZ g i j)) - vmean (fun i ↦ pot n (A i)) ≤
      tmean (fun i j l ↦ pot n (g {i,j,l})) - pmean (fun i j ↦ pot n (pairZ g i j)) := by
    unfold tmean pmean vmean
    rw [← av_sub, ← av_sub]
    exact av_mono (fun i _ ↦ hT i)
  -- Apply joint convexity first within rows, then across rows.
  have hJ : divg n (pmean (pairZ g)) (pairM g) ≤ pmean (fun i j ↦ divg n (pairZ g i j) (g {i,j})) :=
    (divg_av hn hu (f := A) (g := fun i ↦ av (others i) (fun j ↦ g {i,j}))
      (fun i _ ↦ hA i) (fun _ _ ↦ av_nonneg fun _ _ ↦ hg _)).trans
        (av_mono fun i _ ↦ divg_av hn (hs i) (fun j _ ↦ hZ i j) (fun j _ ↦ hg {i,j}))
  -- Expand each loss around its conditional mean.
  have hL : pmean (fun i j ↦ divg n (pairZ g i j) (pairM g)) =
      pmean (fun i j ↦ pot n (pairZ g i j)) - pot n (pmean (pairZ g)) +
        divg n (pmean (pairZ g)) (pairM g) := by
    have haux (i : Fin n) := av_divg (n := n) (hs i) (pairZ g i) (pairM g)
    unfold pmean vmean
    simp_rw [haux, av_add, av_sub]
    rw [av_divg hu]
    ring
  have hQ : triLoss g =
      tmean (fun i j l ↦ pot n (g {i,j,l})) - pmean (fun i j ↦ pot n (pairZ g i j)) +
      pmean (fun i j ↦ divg n (pairZ g i j) (g {i,j})) := by
    unfold triLoss tmean pmean vmean
    rw [← av_sub, ← av_add]
    apply av_congr
    intro i _
    rw [← av_sub, ← av_add]
    exact av_congr fun j hj ↦ av_divg (et_rest hn hj) (fun l ↦ g {i,j,l}) (g {i,j})
  rw [pmean_add, hL, hQ]
  linarith only [hP, hT', hJ]

end Neutral
end

end

/-! ## Entropy -/

section

namespace Neutral
noncomputable section
open scoped Classical
variable {n : ℕ}

/-- The dissipation entering the pair layer controls the full entropy of the
singleton layer. The only pointwise input left here is the scalar inequality. -/
theorem pair_estimate (hn : 5 ≤ n) {G : Graph n} (hG : G.Connected)
    {g : State n → ℝ} (hg : ∀ S, 0 ≤ g S)
    (h1 : vmean (fun i : Fin n ↦ g {i}) = 1) (hm : pairM g ≤ 1)
    (hs : ∀ i : Fin n, g {i} = 1 + alp n * (av (others i) (fun j ↦ g {i,j}) - pairM g))
    (hp : ∀ i j : Fin n, i ≠ j → mass G i j * (pairT G g i j + gam n * g {i,j}) =
      (2-gam n) * g {i,j} - bet n * pairZ g i j)
    (hscalar : ∀ {a μ z t W : ℝ}, 0 ≤ a → 0 ≤ μ → 0 ≤ z → 0 ≤ t → 0 ≤ W → μ ≤ 1 →
      W*(t+gam n*a) = (2-gam n)*a - bet n*z →
      delt n * divg n (1+alp n*(a-μ)) 1 ≤
        W * (divg n t a + divg n t 1) + bet n / 2 * (divg n z a + divg n z μ)) :
    oneLoss g ≤ edgeLoss G g + bet n * triLoss g :=
  ent_merge hn hg hm hp hscalar (ent_one hn hg h1 hm hs)
    (ent_edge hn hG hg) (ent_triple hn hg)

end
end Neutral

end

/-! ## ModConst -/

section

noncomputable section
namespace Neutral
variable {n : ℕ}

theorem mod_s (hn : 5 ≤ n) : 0 < sig n ∧ sig n ≤ 1/5 := by
  have h : (5:ℝ) ≤ n := by exact_mod_cast hn
  unfold sig
  exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) h⟩

theorem mod_g (hn : 5 ≤ n) : 0 < gam n ∧ gam n ≤ 1/4 := by
  have h : (5:ℝ) ≤ n := by exact_mod_cast hn
  unfold gam
  exact ⟨one_div_pos.mpr (by linarith), one_div_le_one_div_of_le (by norm_num) (by linarith)⟩

theorem mod_a (hn : 5 ≤ n) : 3/8 ≤ alp n ∧ alp n ≤ 1/2 := by
  unfold alp
  obtain ⟨h,h'⟩ := mod_g hn
  constructor <;> linarith

theorem mod_b (hn : 5 ≤ n) : 0 < bet n := by
  unfold bet
  linarith [(mod_g hn).2]

theorem mod_d (hn : 5 ≤ n) : 0 < delt n := by
  unfold delt
  have h := (mod_g hn).1
  positivity

theorem mod_const (hn : 5 ≤ n) : delt n * (alp n)^2 ≤ bet n / 4 := by
  obtain ⟨h,h'⟩ := mod_g hn
  unfold delt alp bet
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0:ℝ) < 2 + 7 * gam n / 5)]
  nlinarith

end Neutral
end

end

/-! ## ModFact -/

section

namespace Neutral

/-- Bernoulli's inequality at the square root gives a quadratic estimate. -/
private lemma mod_fact_lower {a p : ℝ} (ha : 1 < a) (hp : 1 ≤ p) :
    p^2 * (a-1)^2 ≤ 2 * (a+1) * (a^(p/2)-1)^2 := by
  have ha0 : 0 < a := by linarith
  have hr : 1 ≤ Real.sqrt a := Real.one_le_sqrt.mpr ha.le
  have he : p * (Real.sqrt a - 1) ≤ a^(p/2) - 1 := by
    have h := one_add_mul_self_le_rpow_one_add
      (show -1 ≤ Real.sqrt a - 1 by linarith) hp
    rw [show 1 + (Real.sqrt a - 1) = Real.sqrt a by ring, Real.sqrt_eq_rpow,
      ← Real.rpow_mul ha0.le, show 1 / (2:ℝ) * p = p / 2 by ring] at h
    rw [Real.sqrt_eq_rpow]
    linarith
  have hs : (Real.sqrt a + 1)^2 ≤ 2 * (a+1) := by
    nlinarith [Real.sq_sqrt ha0.le, sq_nonneg (Real.sqrt a - 1)]
  calc
    _ = (Real.sqrt a + 1)^2 * (p * (Real.sqrt a - 1))^2 := by
      rw [← mul_pow, ← mul_pow, show (Real.sqrt a + 1) * (p * (Real.sqrt a - 1)) =
        p * (a - 1) by rw [show (Real.sqrt a + 1) * (p * (Real.sqrt a - 1)) =
          p * ((Real.sqrt a)^2 - 1) by ring, Real.sq_sqrt ha0.le]]
    _ ≤ _ := mul_le_mul hs (pow_le_pow_left₀
      (mul_nonneg (by linarith) (sub_nonneg.mpr hr)) he 2) (sq_nonneg _) (by positivity)

private lemma mod_fact_power {n : ℕ} (hn : 5 ≤ n) {a : ℝ} (ha : 1 < a) (ha5 : a ≤ 5) :
    a^(sig n) ≤ 1 + 2 * gam n := by
  obtain ⟨hs, hs'⟩ := mod_s hn
  have hn' : (5:ℝ) ≤ n := by exact_mod_cast hn
  have hsg : sig n ≤ gam n := one_div_le_one_div_of_le (by linarith) (by linarith)
  calc
    _ ≤ ((1 + (2:ℝ)/5)^5)^(sig n) := Real.rpow_le_rpow (by linarith)
      (ha5.trans (by norm_num)) hs.le
    _ = (1 + (2:ℝ)/5)^(5 * sig n) := by
      rw [← Real.rpow_natCast_mul (by norm_num : 0 ≤ 1 + (2:ℝ)/5)]
      norm_num
    _ ≤ 1 + (5 * sig n) * (2/5) :=
      rpow_one_add_le_one_add_mul_self (by norm_num) (by positivity) (by linarith)
    _ ≤ _ := by linarith

private lemma mod_fact_denom {n : ℕ} (hn : 5 ≤ n) {a : ℝ} (ha : 1 < a) (ha5 : a ≤ 5) :
    bet n * (a^(expo n) + 1 + 2 * gam n * a) ≤ expo n * (1 + gam n) * (a+1) := by
  have hn' : (5:ℝ) ≤ n := by exact_mod_cast hn
  have ha0 : 0 < a := by linarith
  have hg := (mod_g hn).1
  have hpg : expo n * (1 + gam n) = 1 + 2 * gam n := by
    have hn0 : (0:ℝ) < n := by linarith
    have hn1 : 0 < (n:ℝ) - 1 := by linarith
    unfold expo sig gam
    field_simp
    ring
  rw [hpg]
  have hpa : a^(expo n) ≤ a * (1 + 2 * gam n) := by
    unfold expo
    rw [Real.rpow_add ha0, Real.rpow_one]
    exact mul_le_mul_of_nonneg_left (mod_fact_power hn ha ha5) ha0.le
  calc
    _ ≤ bet n * (a * (1 + 2 * gam n) + 1 + 2 * gam n * a) :=
      mul_le_mul_of_nonneg_left (by linarith) (mod_b hn).le
    _ ≤ _ := by
      unfold bet
      nlinarith [mul_nonneg ha0.le (sq_nonneg (gam n))]

theorem mod_fact {n : ℕ} (hn : 5 ≤ n) {a : ℝ} (ha : 1 < a) (ha5 : a ≤ 5) :
    sig n * expo n * bet n / 8 * (a*(a-1)^2 / (((a+1)/2)^2)) ≤
      (1+gam n)*a*sig n*(a^(expo n/2)-1)^2 / (a^(expo n)+1+2*gam n*a) := by
  have ha0 : 0 < a := by linarith
  have hs := (mod_s hn).1
  have hg := (mod_g hn).1
  have hp : 1 ≤ expo n := by unfold expo; linarith
  have hp0 : 0 < expo n := by linarith
  have hd := mod_fact_denom hn ha ha5
  have hv := mod_fact_lower ha hp
  apply (le_div_iff₀ (by positivity : 0 < a^(expo n)+1+2*gam n*a)).mpr
  calc
    _ = (sig n * expo n * a * (a-1)^2 / (2*(a+1)^2)) *
        (bet n * (a^(expo n)+1+2*gam n*a)) := by field_simp; norm_num
    _ ≤ (sig n * expo n * a * (a-1)^2 / (2*(a+1)^2)) *
        (expo n * (1+gam n) * (a+1)) :=
      mul_le_mul_of_nonneg_left hd (by positivity)
    _ = ((1+gam n)*a*sig n / (2*(a+1))) * ((expo n)^2 * (a-1)^2) := by
      field_simp
    _ ≤ ((1+gam n)*a*sig n / (2*(a+1))) * (2*(a+1)*(a^(expo n/2)-1)^2) :=
      mul_le_mul_of_nonneg_left hv (by positivity)
    _ = _ := by field_simp

end Neutral

end

/-! ## ModHell -/

section

namespace Neutral

private theorem mod_hell_sq {x : ℝ} (hx : 0 ≤ x) (p : ℝ) :
    (x ^ (p / 2)) ^ 2 = x ^ p := by
  rw [← Real.rpow_mul_natCast hx]
  norm_num

private theorem mod_hell_div {x y s : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : 0 ≤ s)
    (hs1 : s ≤ 1) :
    s * (x ^ ((1+s)/2) - y ^ ((1+s)/2)) ^ 2 ≤
      x ^ (1+s) - y ^ (1+s) - (1+s) * y ^ s * (x-y) := by
  have hp : 0 < 1+s := by linarith
  have hq : 0 ≤ 1-s := by linarith
  have h1 : (1-s)/(1+s) + (2*s)/(1+s) = 1 := by field_simp; ring
  have hm := Real.geom_mean_le_arith_mean2_weighted
    (div_nonneg hq hp.le) (div_nonneg (show 0 ≤ 2*s by positivity) hp.le)
    (Real.rpow_nonneg hx (1+s))
    (mul_nonneg (Real.rpow_nonneg hx ((1+s)/2)) (Real.rpow_nonneg hy ((1+s)/2))) h1
  rw [Real.mul_rpow (Real.rpow_nonneg hx _) (Real.rpow_nonneg hy _),
    ← Real.rpow_mul hx, ← Real.rpow_mul hx, ← Real.rpow_mul hy,
    show (1+s)*((1-s)/(1+s)) = 1-s by field_simp,
    show (1+s)/2*(2*s/(1+s)) = s by field_simp,
    ← mul_assoc, ← Real.rpow_add_of_nonneg hx hq hs, sub_add_cancel, Real.rpow_one] at hm
  have ham : x*y^s*(1+s) ≤ (1-s)*x^(1+s) + 2*s*(x^((1+s)/2)*y^((1+s)/2)) := by
    apply (le_div_iff₀ hp).mp
    convert hm using 1
    ring
  have hy1 : y^(1+s) = y * y^s := by
    rw [Real.rpow_add_of_nonneg hy zero_le_one hs, Real.rpow_one]
  rw [sub_sq, mod_hell_sq hx, mod_hell_sq hy, hy1]
  linarith only [ham]

private theorem mod_hell_frac {X V t v : ℝ} (hV : 1 ≤ V) (hv : 0 ≤ v)
    (hX : t ≤ X^2 ∨ (t ≤ 1 ∧ X ≤ 1)) :
    (V-1)^2 * (t + v) ≤ ((X-V)^2 + (X-1)^2) * (V^2 + 1 + 2*v) := by
  rcases hX with h | ⟨ht, hx⟩
  · have h0 := mul_le_mul_of_nonneg_left (add_le_add_left h v) (sq_nonneg (V-1))
    nlinarith only [h0, sq_nonneg ((V+1)*X-(V^2+1)),
      mul_nonneg hv (sq_nonneg (2*X-V-1))]
  · have h1 : (V-1)^2 ≤ (X-V)^2 + (X-1)^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hV) (sub_nonneg.mpr hx), sq_nonneg (X-1)]
    calc
      _ ≤ (V-1)^2 * (V^2 + 1 + 2*v) :=
        mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg V]) (sq_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 (by positivity)

theorem mod_hell {n : ℕ} (hn : 5 ≤ n) {a z t W : ℝ} (ha : 1 < a) (ht : 0 ≤ t)
    (hw : 0 ≤ W) (he : W*(t+gam n*a) = (2-gam n)*a - bet n*z) (hz : z ≤ a) :
    (1+gam n)*a*sig n*(a^(expo n/2)-1)^2 / (a^(expo n)+1+2*gam n*a) ≤
      W*(divg n t a + divg n t 1) := by
  obtain ⟨hs, hs'⟩ := mod_s hn
  have hg := (mod_g hn).1
  have ha0 : 0 ≤ a := by linarith
  have hs1 : sig n ≤ 1 := by linarith
  have hp : 0 ≤ expo n / 2 := by unfold expo; positivity
  have hw' : (1+gam n)*a ≤ W*(t+gam n*a) := by
    rw [he]
    have h := mul_le_mul_of_nonneg_left hz (mod_b hn).le
    unfold bet at h ⊢
    linarith only [h]
  let X := t^(expo n/2)
  let V := a^(expo n/2)
  have hV : 1 ≤ V := Real.one_le_rpow ha.le hp
  have hX : t ≤ X^2 ∨ (t ≤ 1 ∧ X ≤ 1) := by
    rcases le_total t 1 with h | h
    · exact Or.inr ⟨h, Real.rpow_le_one ht h hp⟩
    · left
      unfold X
      rw [mod_hell_sq ht]
      exact (Real.rpow_one t).symm.le.trans
        (Real.rpow_le_rpow_of_exponent_le h (by unfold expo; linarith))
  have hfrac := mod_hell_frac hV (mul_nonneg hg.le ha0) hX
  have hv2 : V^2 = a^(expo n) := mod_hell_sq ha0 _
  rw [hv2, ← mul_assoc (2:ℝ) (gam n) a] at hfrac
  have hd : sig n * ((X-V)^2 + (X-1)^2) ≤ divg n t a + divg n t 1 := by
    rw [mul_add]
    refine add_le_add (mod_hell_div ht ha0 hs.le hs1) ?_
    have hdiv := mod_hell_div ht (show (0:ℝ) ≤ 1 by norm_num) hs.le hs1
    rw [Real.one_rpow] at hdiv
    exact hdiv
  have hden : 0 < a^(expo n) + 1 + 2 * gam n * a := by positivity
  rw [div_le_iff₀ hden]
  calc
    _ ≤ W*(t+gam n*a)*sig n*(V-1)^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hw' hs.le) (sq_nonneg _)
    _ = W * sig n * ((V-1)^2 * (t+gam n*a)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hfrac (mul_nonneg hw hs.le)
    _ = W * (sig n * ((X-V)^2 + (X-1)^2)) * (a^(expo n)+1+2*gam n*a) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd hw) hden.le

end Neutral

end

/-! ## ModDeriv -/

section

noncomputable section
namespace Neutral
open Set

theorem mod_taylor {f g : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hf' : ∀ x ∈ Ioo a b, HasDerivAt f (g x) x)
    (hg' : ∀ x ∈ Ioo a b, ∃ u, HasDerivAt g u x ∧ c ≤ u) :
    f a + g a * (b-a) + c/2 * (b-a)^2 ≤ f b := by
  have lower : ∀ x ∈ Ioo a b, g a + c*(x-a) ≤ g x := by
    intro x hx
    have hm : MonotoneOn (fun y ↦ g y - c*y) (Icc a b) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
      · exact hg.sub (continuousOn_const.mul continuousOn_id)
      · rw [interior_Icc]
        intro y hy
        obtain ⟨_,hd,_⟩ := hg' y hy
        exact (hd.sub ((hasDerivAt_id' y).const_mul c)).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro y hy
        obtain ⟨u,hd,hu⟩ := hg' y hy
        change 0 ≤ deriv (g - fun y ↦ c*y) y
        rw [(hd.sub ((hasDerivAt_id' y).const_mul c)).deriv]
        linarith
    have h := hm (left_mem_Icc.mpr hab) (Ioo_subset_Icc_self hx) hx.1.le
    dsimp at h
    linarith
  have hm : MonotoneOn (fun y ↦ f y - (g a * (y-a) + c/2 * (y-a)^2)) (Icc a b) := by
    have derivBound (y : ℝ) (hy : y ∈ Ioo a b) :
        HasDerivAt (fun y ↦ f y - (g a * (y-a) + c/2 * (y-a)^2))
          (g y - (g a * 1 + c/2 * ((2:ℕ) * (y-a)^(2-1) * 1))) y := by
      have hd := (hasDerivAt_id' y).sub_const a
      exact (hf' y hy).sub ((hd.const_mul (g a)).add ((hd.pow 2).const_mul (c/2)))
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    · exact hf.sub (by fun_prop)
    · rw [interior_Icc]
      exact fun y hy ↦ (derivBound y hy).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro y hy
      rw [(derivBound y hy).deriv]
      norm_num
      linarith [lower y hy]
  have h := hm (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  dsimp at h
  linarith
end Neutral
end

end

/-! ## ModLow -/

section

noncomputable section
namespace Neutral
namespace ModLow

variable {n : ℕ}

lemma mean_rpow {x y q : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    (x ^ q + y ^ q) / 2 ≤ ((x+y)/2) ^ q := by
  have h := (Real.concaveOn_rpow hq hq').2 (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr hy)
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simpa only [smul_eq_mul, show (1:ℝ)/2*x+1/2*y=(x+y)/2 by ring,
    show (1:ℝ)/2*x^q+1/2*y^q=(x^q+y^q)/2 by ring] using h

lemma minimizer (hn : 5 ≤ n) {a μ : ℝ} (ha : 0 ≤ a) (hm : 0 ≤ μ)
    (hp : 0 < (a+μ)/2) :
    ∃ z : ℝ, 0 < z ∧ z ≤ (a+μ)/2 ∧ 2*der n z = der n a + der n μ := by
  obtain ⟨hs, hs'⟩ := mod_s hn
  let y := (a^(sig n) + μ^(sig n))/2
  have hy : 0 < y := by
    have h : 0 < a ∨ 0 < μ := by by_contra! h; linarith
    unfold y
    rcases h with h|h <;> positivity
  let z := y ^ (sig n)⁻¹
  have hz : 0 < z := Real.rpow_pos_of_pos hy _
  have hz' : z ^ sig n = y := Real.rpow_inv_rpow hy.le hs.ne'
  refine ⟨z, hz, ?_, ?_⟩
  · rw [← Real.rpow_le_rpow_iff hz.le hp.le hs, hz']
    exact mean_rpow ha hm hs.le (by linarith)
  · unfold der
    rw [hz']
    unfold y
    ring

lemma cauchy {x y m q : ℝ} (hx : 0 < x) (hy : 0 < y) (hm : (x+y)/2 ≤ m)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (u v : ℝ) :
    (u-v)^2 / (2 * m^q) ≤ u^2/x^q + v^2/y^q := by
  have h : x^q + y^q ≤ 2 * m^q := by
    have h := (mean_rpow hx.le hy.le hq hq').trans
      (Real.rpow_le_rpow (by positivity) hm hq)
    linarith
  apply le_trans (div_le_div_of_nonneg_left (sq_nonneg (u-v)) (by positivity) h)
  have h₁ : 0 < x^q := by positivity
  have h₂ : 0 < y^q := by positivity
  field_simp
  nlinarith only [sq_nonneg (u*y^q + v*x^q)]

def path (x z t : ℝ) : ℝ := x + t*(z-x)

lemma path_pos {x z t : ℝ} (hx : 0 ≤ x) (hz : 0 < z) (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    0 < path x z t := by
  unfold path
  nlinarith [mul_nonneg hx (sub_nonneg.mpr ht.2.le), mul_pos ht.1 hz]

lemma path_deriv (x z t : ℝ) : HasDerivAt (path x z) (z-x) t := by
  unfold path
  simpa only [one_mul] using (((hasDerivAt_id' t).mul_const (z-x)).const_add x)

lemma pot_path_deriv (hn : 5 ≤ n) (x z t : ℝ) :
    HasDerivAt (fun t ↦ pot n (path x z t)) (der n (path x z t) * (z-x)) t := by
  have hs := (mod_s hn).1
  have h₁ : 1 ≤ expo n := by unfold expo; linarith
  have h₂ : expo n - 1 = sig n := by unfold expo; ring
  unfold pot der
  convert (path_deriv x z t).rpow_const (Or.inr h₁) using 1
  rw [h₂]
  ring

lemma der_path_deriv {x z t : ℝ} (hx : 0 ≤ x) (hz : 0 < z) (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt (fun t ↦ der n (path x z t) * (z-x))
      (sig n * expo n * ((z-x)^2 / path x z t ^ (1 - sig n))) t := by
  have hp := path_pos hx hz ht
  have h := ((path_deriv x z t).rpow_const (p:=sig n) (Or.inl hp.ne')).const_mul (expo n)
  unfold der
  convert h.mul_const (z-x) using 1
  rw [show sig n-1 = -(1-sig n) by ring, Real.rpow_neg hp.le]
  ring

end ModLow

open ModLow

private lemma mod_low_aux {n : ℕ} (hn : 5 ≤ n) {a μ z : ℝ} (ha : 0 ≤ a)
    (hm : 0 ≤ μ) (hz : 0 < z) (hz' : z ≤ (a+μ)/2) :
    sig n * expo n * ((a-μ)^2 / (2 * ((a+μ)/2)^(1-sig n))) / 2 ≤
      divg n z a + divg n z μ := by
  obtain ⟨hs,hs'⟩ := mod_s hn
  have he : 0 < expo n := by unfold expo; positivity
  let f := fun t ↦ pot n (path a z t) + pot n (path μ z t)
  let g := fun t ↦ der n (path a z t)*(z-a) + der n (path μ z t)*(z-μ)
  let c := sig n * expo n * ((a-μ)^2 / (2 * ((a+μ)/2)^(1-sig n)))
  have cp (x : ℝ) : Continuous (path x z) := by unfold path; fun_prop
  have cf : ∀ x : ℝ, Continuous (fun t ↦ pot n (path x z t)) := by
    intro x
    exact (Real.continuous_rpow_const he.le).comp (cp x)
  have cg : ∀ x : ℝ, Continuous (fun t ↦ der n (path x z t) * (z-x)) := by
    intro x
    exact (continuous_const.mul ((Real.continuous_rpow_const hs.le).comp
      (cp x))).mul
      continuous_const
  have hfg : ∀ t ∈ Set.Ioo (0:ℝ) 1, HasDerivAt f (g t) t :=
    fun t _ ↦ (pot_path_deriv hn a z t).add (pot_path_deriv hn μ z t)
  have hgg : ∀ t ∈ Set.Ioo (0:ℝ) 1, ∃ u, HasDerivAt g u t ∧ c ≤ u := by
    intro t ht
    refine ⟨_, (der_path_deriv (n:=n) ha hz ht).add (der_path_deriv hm hz ht), ?_⟩
    have hs₁ : (path a z t + path μ z t)/2 ≤ (a+μ)/2 := by
      unfold path
      linarith [mul_le_mul_of_nonneg_left hz' ht.1.le]
    have h := ModLow.cauchy (path_pos ha hz ht) (path_pos hm hz ht) hs₁
      (show 0 ≤ 1-sig n by linarith) (by linarith) (z-a) (z-μ)
    rw [show ((z-a)-(z-μ))^2 = (a-μ)^2 by ring] at h
    unfold c
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  have h := mod_taylor (f:=f) (g:=g) (c:=c) (show (0:ℝ) ≤ 1 by norm_num)
    ((cf a).add (cf μ)).continuousOn ((cg a).add (cg μ)).continuousOn hfg hgg
  change c/2 ≤ _
  have h₀ (x : ℝ) : path x z 0 = x := by unfold path; ring
  have h₁ (x : ℝ) : path x z 1 = z := by unfold path; ring
  simp only [f, g, h₀, h₁, sub_zero, one_pow, mul_one] at h
  unfold divg
  linarith

theorem mod_low {n : ℕ} (hn : 5 ≤ n) {a μ z : ℝ} (ha : 0≤a) (hm : 0≤μ) (hz : 0≤z)
    (hp : 0 < (a+μ)/2) : sig n*expo n*bet n/8 * ((a-μ)^2 / (((a+μ)/2)^(1-sig n))) ≤
      bet n / 2 * (divg n z a + divg n z μ) := by
  obtain ⟨w, hw, hw', he⟩ := ModLow.minimizer hn ha hm hp
  have hmin : divg n w a + divg n w μ ≤ divg n z a + divg n z μ := by
    have h := divg_nonneg hn hz hw.le
    unfold divg at h ⊢
    linarith only [h, congrArg (fun u ↦ u * (z-w)) he]
  have h := mul_le_mul_of_nonneg_left ((mod_low_aux hn ha hm hw hw').trans hmin)
    (show 0 ≤ bet n/2 by have := mod_b hn; positivity)
  convert h using 1
  ring

end Neutral
end

end

/-! ## ModRat -/

section

namespace Neutral

set_option maxHeartbeats 1200000 in
private theorem modRatPoly {h r : ℝ} (hh : 0 ≤ h) (hr : 1 ≤ r) :
    0 ≤ 5 * (5+h) * (5-2*r+h) * (4+3*r+4*h) * (1+h)
      - (3+h)^2 * r^2 * ((4-2*r)*(20+15*r+20*h) - 8*r*(5-2*r+h)) := by
  let y := r - 4/3
  have hy : -(1/3 : ℝ) ≤ y := by unfold y; linarith
  have h0 : 0 ≤ 104/9 + 29/3*y := by linarith
  have h1 : 0 ≤ 1194 + 852*y := by linarith
  have h2 : 0 ≤ 11716/27 + 1309/9*y := by linarith
  have h3 : 0 ≤ 1724 + 1000*y := by linarith
  have h4 : 0 ≤ 39860/81 + 2351/27*y := by linarith
  have h5 : 0 ≤ 2374/3 + 1148/3*y := by linarith
  have h6 : 0 ≤ 1604/9 + 53/3*y := by linarith
  have h7 : 0 ≤ 112 + 48*y := by linarith
  calc
    0 ≤ ((104/9 + 29/3*y) + (1194 + 852*y)*y^2 + 126*y^4)
        + h * ((11716/27 + 1309/9*y) + (1724 + 1000*y)*y^2 + 84*y^4)
        + h^2 * ((39860/81 + 2351/27*y) + (2374/3 + 1148/3*y)*y^2 + 14*y^4)
        + h^3 * ((1604/9 + 53/3*y) + (112 + 48*y)*y^2)
        + 20*h^4 := by positivity
    _ = _ := by unfold y; ring

set_option maxHeartbeats 1000000 in
private theorem modRatCore {h r : ℝ} (hh : 0 ≤ h) (hr : 1 ≤ r) (hm : 0 < 5-2*r+h) :
    (4*r/(1+h))^2 * (1 - (4*r/(1+h))/(10*(1+3*(4*r/(1+h))/16))) ≤
      (4*r/(1+h))^2 / ((5-2*r+h)/(1+h)) +
        ((5+h)/(1+h)) * (4/(1+h))^2 / (((3+h)/(1+h))^2) := by
  have hr0 : 0 < r := by linarith
  have heq : (4*r/(1+h))/(10*(1+3*(4*r/(1+h))/16)) =
      8*r / (5*(4+3*r+4*h)) := by
    field_simp
    ring
  rw [heq]
  have hm2 : 0 < 5-r*2+h := by linarith
  field_simp
  linarith only [modRatPoly hh hr]

/-- The rational inequality obtained from the curvature bounds at a moderate argument. -/
theorem mod_rat {a μ : ℝ} (ha : 1 < a) (ha5 : a ≤ 5) (hm : μ ≤ 1)
    (hmid : 1 < (a+μ)/2) :
    (a-μ)^2 * (1 - (a-μ)/(10*(1+3*(a-μ)/16))) ≤
      (a-μ)^2 / ((a+μ)/2) + a*(a-1)^2 / (((a+1)/2)^2) := by
  let h := 4 / (a-1) - 1
  let r := (a-μ)/(a-1)
  have hb : 0 < a-1 := by linarith
  have hh : 0 ≤ h := sub_nonneg.mpr ((le_div_iff₀ hb).mpr (by linarith))
  have hr : 1 ≤ r := (le_div_iff₀ hb).mpr (by linarith)
  have hr2 : r < 2 := (div_lt_iff₀ hb).mpr (by linarith)
  have hc := modRatCore hh hr (by linarith)
  have hd : 4*r/(1+h) = a-μ := by unfold r h; field_simp; ring
  have he : (5-2*r+h)/(1+h) = (a+μ)/2 := by unfold r h; field_simp; ring
  have hf : (5+h)/(1+h) = a := by unfold h; field_simp; ring
  have hg : 4/(1+h) = a-1 := by unfold h; field_simp; ring
  have hk : (3+h)/(1+h) = (a+1)/2 := by unfold h; field_simp; ring
  rwa [hd, he, hf, hg, hk] at hc

end Neutral

end

/-! ## ModSmall -/

section

noncomputable section
namespace Neutral
open Set

private theorem mod_inner {n : ℕ} (hn : 5 ≤ n) {m h : ℝ} (hm : 0 < m)
    (hm1 : m ≤ 1) (hh : m ≤ 1+h) :
    divg n (1+h) 1 ≤ (sig n * expo n / 2) * h^2 / (m^(1-sig n)) := by
  obtain ⟨hs,hs'⟩ := mod_s hn
  have hp : 0 < expo n := by unfold expo; positivity
  let f : ℝ → ℝ := fun x ↦ -((1+h*x)^(expo n))
  let g : ℝ → ℝ := fun x ↦ -(h * expo n * (1+h*x)^(sig n))
  have hmx (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : m ≤ 1+h*x := by
    nlinarith only [mul_le_mul_of_nonneg_right hh hx.1,
      mul_le_mul_of_nonneg_right hm1 (sub_nonneg.mpr hx.2)]
  have hf : ContinuousOn f (Icc (0:ℝ) 1) := by
    exact (ContinuousOn.rpow_const (by fun_prop)
      (fun x hx ↦ Or.inl (ne_of_gt (hm.trans_le (hmx x hx))))).neg
  have hg : ContinuousOn g (Icc (0:ℝ) 1) := by
    exact (continuousOn_const.mul (ContinuousOn.rpow_const (by fun_prop)
      (fun x hx ↦ Or.inl (ne_of_gt (hm.trans_le (hmx x hx)))))).neg
  have df : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt f (g x) x := by
    intro x hx
    have hx' := hm.trans_le (hmx x (Ioo_subset_Icc_self hx))
    have hd := (((hasDerivAt_id' x).const_mul h).const_add 1).rpow_const
      (p := expo n) (Or.inl hx'.ne')
    simpa [f, g, expo] using! hd.neg
  let c := -(sig n * expo n * h^2 / (m^(1-sig n)))
  have dg : ∀ x ∈ Ioo (0:ℝ) 1, ∃ u, HasDerivAt g u x ∧ c ≤ u := by
    intro x hx
    have hl := hmx x (Ioo_subset_Icc_self hx)
    have hx' := hm.trans_le hl
    have hd := (((hasDerivAt_id' x).const_mul h).const_add 1).rpow_const
      (p := sig n) (Or.inl hx'.ne')
    refine ⟨_, (hd.const_mul (h * expo n)).neg, ?_⟩
    dsimp [c]
    rw [neg_le_neg_iff, show sig n - 1 = -(1-sig n) by ring, Real.rpow_neg hx'.le]
    have hl' := Real.rpow_le_rpow hm.le hl (by linarith : 0 ≤ 1-sig n)
    convert div_le_div_of_nonneg_left (by positivity : 0 ≤ sig n * expo n * h^2)
      (by positivity : 0 < m^(1-sig n)) hl' using 1
    ring
  have hest := mod_taylor zero_le_one hf hg df dg
  simp only [f, g, c, mul_zero, add_zero, mul_one, Real.one_rpow, sub_zero, one_pow] at hest
  simp only [divg, pot, der, Real.one_rpow]
  simp only [div_eq_mul_inv] at hest ⊢
  linarith only [hest]

theorem mod_small {n : ℕ} (hn : 5 ≤ n) {a μ : ℝ} (hm1 : μ ≤ 1)
    (hp : 0 < (a+μ)/2) (hmid : (a+μ)/2 ≤ 1) :
    delt n * divg n (1+alp n*(a-μ)) 1 ≤
      sig n*expo n*bet n/8 * ((a-μ)^2 / (((a+μ)/2)^(1-sig n))) := by
  obtain ⟨hal, hau⟩ := mod_a hn
  have hh : (a+μ)/2 ≤ 1 + alp n * (a-μ) := by
    rcases le_total a μ with h|h
    · nlinarith only [hm1, mul_le_mul_of_nonpos_right hau (sub_nonpos.mpr h)]
    · nlinarith only [hmid, mul_nonneg (by linarith : 0 ≤ alp n) (sub_nonneg.mpr h)]
  have hs := (mod_s hn).1
  have he : 0 < expo n := by unfold expo; positivity
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left (mod_inner hn hp hmid hh) (mod_d hn).le
    _ = (delt n * (alp n)^2) *
        (sig n*expo n/2 * ((a-μ)^2 / (((a+μ)/2)^(1-sig n)))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mod_const hn) (by positivity)
    _ = _ := by ring

end Neutral
end

end

/-! ## ModUp -/

section

noncomputable section
namespace Neutral

private theorem mod_up_curvature {s u h : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hu : 0 ≤ u) (hh : 0 ≤ h) :
    (1 + u) ^ (s - 1) ≤ 1 - (1 - s) / (1 + h/2)^2 * ((1+h)*u - u^2) := by
  have h1 : 0 < 1 + u := by positivity
  have h2 : 0 < 1 + h/2 := by positivity
  have hr := rpow_one_add_le_one_add_mul_self (by linarith : -1 ≤ u) hs hs1
  rw [Real.rpow_sub_one h1.ne']
  have hk := mul_nonneg (mul_nonneg (sub_nonneg.mpr hs1) hu) (sq_nonneg (u-h/2))
  calc
    _ ≤ (1 + s*u)/(1+u) := div_le_div_of_nonneg_right hr h1.le
    _ ≤ _ := by
      field_simp
      nlinarith only [hk]

private theorem mod_up_mono {f f' : ℝ → ℝ}
    (hf : ∀ x, 0 ≤ x → HasDerivAt f (f' x) x)
    (hf' : ∀ x, 0 ≤ x → 0 ≤ f' x) {h : ℝ} (hh : 0 ≤ h) :
    f 0 ≤ f h := by
  exact monotoneOn_of_hasDerivWithinAt_nonneg (f := f) (f' := f') (convex_Ici (0:ℝ))
    (fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hf x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx ↦ hf' x (interior_subset hx))
    (Set.mem_Ici.mpr (le_refl (0:ℝ))) (Set.mem_Ici.mpr hh) hh

private theorem mod_up_poly {s h : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (hh : 0 ≤ h) :
    (1 + h) ^ (1 + s) - 1 - (1 + s)*h ≤
      s*(1+s)/2*h^2 * (1 - (1-s)*h/(3*(1+h/2))) := by
  let c := (1-s) / (1+h/2)^2
  let F : ℝ → ℝ := fun u ↦
    s*(1+s) * (u^2/2 - c * ((1+h)*u^3/6 - u^4/12)) +
    (1+s)*u - (1+u)^(1+s)
  let G : ℝ → ℝ := fun u ↦
    s*(1+s) * (u - c * ((1+h)*u^2/2 - u^3/3)) +
    (1+s) - (1+s) * (1+u)^s
  let H : ℝ → ℝ := fun u ↦ s*(1+s) *
    (1 - c*((1+h)*u - u^2) - (1+u)^(s-1))
  have hG : ∀ u, 0 ≤ u → HasDerivAt G (H u) u := by
    intro u hu
    have hi := hasDerivAt_id' u
    have hr := (hi.const_add (1:ℝ)).rpow_const
      (p := s) (Or.inl (by change (1:ℝ)+u ≠ 0; positivity))
    have hp := ((((hi.pow 2).const_mul (1+h)).div_const 2).sub ((hi.pow 3).div_const 3))
    have hd := (((hi.sub (hp.const_mul c)).const_mul (s*(1+s))).add_const (1+s)).sub
      (hr.const_mul (1+s))
    convert hd using 1
    dsimp [H]
    ring
  have hF : ∀ u, 0 ≤ u → HasDerivAt F (G u) u := by
    intro u hu
    have hi := hasDerivAt_id' u
    have hr := (hi.const_add (1:ℝ)).rpow_const
      (p := 1+s) (Or.inl (by change (1:ℝ)+u ≠ 0; positivity))
    have hp := ((((hi.pow 3).const_mul (1+h)).div_const 6).sub ((hi.pow 4).div_const 12))
    have hd := (((((hi.pow 2).div_const 2).sub (hp.const_mul c)).const_mul
      (s*(1+s))).add (hi.const_mul (1+s))).sub hr
    convert hd using 1
    dsimp [G]
    rw [add_sub_cancel_left]
    ring
  have hH : ∀ u, 0 ≤ u → 0 ≤ H u := by
    intro u hu
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (mod_up_curvature hs hs1 hu hh))
  have hG0 : ∀ u, 0 ≤ u → 0 ≤ G u := by
    intro u hu
    have hx := mod_up_mono hG hH hu
    simpa [show G 0 = 0 by simp [G]] using hx
  have hf := mod_up_mono hF hG0 hh
  have he : s*(1+s) * (h^2/2 - c * ((1+h)*h^3/6 - h^4/12)) =
      s*(1+s)/2*h^2 * (1 - (1-s)*h/(3*(1+h/2))) := by
    dsimp [c]
    have hh' : 0 < 1 + h/2 := by positivity
    field_simp
    ring
  simp only [F, zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0),
    zero_pow (by decide : 4 ≠ 0), mul_zero, zero_div, sub_zero, add_zero,
    Real.one_rpow, he] at hf
  linarith

private theorem mod_up_coef {s a d : ℝ} (hs : s ≤ 1/5) (ha : 3/8 ≤ a) (hd : 0 ≤ d) :
    d / (10*(1+3*d/16)) ≤ (1-s)*(a*d)/(3*(1+a*d/2)) := by
  have ha' : 0 < a := by linarith
  have hs' : 4/5 ≤ 1-s := by linarith
  have h1 : 0 < 10*(1+3*d/16) := by positivity
  have h2 : 0 < 3*(1+a*d/2) := by positivity
  calc
    _ ≤ (4/5)*(a*d)/(3*(1+a*d/2)) := by
      rw [div_le_div_iff₀ h1 h2]
      nlinarith only [mul_le_mul_of_nonneg_right ha hd]
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hs' (by positivity)) h2.le

theorem mod_up {n : ℕ} (hn : 5 ≤ n) {d : ℝ} (hd : 0 ≤ d) :
    delt n * divg n (1+alp n*d) 1 ≤ sig n*expo n*bet n/8 * (d^2 * (1 - d/(10*(1+3*d/16)))) := by
  obtain ⟨hs,hs'⟩ := mod_s hn
  have ha := (mod_a hn).1
  have ha' : 0 < alp n := by linarith
  have hd' := mod_d hn
  have he : 0 < expo n := by unfold expo; positivity
  have hpos : 0 ≤ 1 - d/(10*(1+3*d/16)) := by
    rw [sub_nonneg, div_le_iff₀ (by positivity : 0 < 10*(1+3*d/16))]
    linarith
  have hdiv : divg n (1+alp n*d) 1 ≤
      sig n*expo n/2*(alp n*d)^2 * (1 - (1-sig n)*(alp n*d)/(3*(1+alp n*d/2))) := by
    simpa [divg,pot,der,expo] using
      mod_up_poly hs.le (by linarith) (mul_nonneg ha'.le hd)
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left hdiv hd'.le
    _ = sig n*expo n/2*d^2 * (delt n*(alp n)^2) *
        (1 - (1-sig n)*(alp n*d)/(3*(1+alp n*d/2))) := by ring
    _ ≤ sig n*expo n/2*d^2 * (delt n*(alp n)^2) *
        (1 - d/(10*(1+3*d/16))) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_left (mod_up_coef hs' ha hd) 1) (by positivity)
    _ ≤ sig n*expo n/2*d^2 * (bet n/4) * (1 - d/(10*(1+3*d/16))) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mod_const hn) (by positivity)) hpos
    _ = _ := by ring

end Neutral
end

end

/-! ## ModZ -/

section

noncomputable section
namespace Neutral
open Set
variable {n : ℕ}

private theorem modZ_divg_deriv (hn : 5 ≤ n) (x μ : ℝ) :
    HasDerivAt (fun y ↦ divg n y μ) (der n x - der n μ) x := by
  have he : 1 ≤ expo n := by unfold expo; linarith [(mod_s hn).1]
  have hd := (Real.hasDerivAt_rpow_const (x := x) (Or.inr he)).sub_const (pot n μ)
  have heq : expo n - 1 = sig n := by unfold expo; ring
  rw [heq] at hd
  have h := hd.sub (((hasDerivAt_id' x).sub_const μ).const_mul (der n μ))
  rw [mul_one] at h
  exact h

private theorem modZ_der_deriv (n : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (der n) (expo n * (sig n * x ^ (sig n - 1))) x :=
  (Real.hasDerivAt_rpow_const (p := sig n) (Or.inl hx.ne')).const_mul (expo n)

private theorem modZ_mono (hn : 5 ≤ n) {a μ z : ℝ} (hm : 0 ≤ μ) (ha : μ ≤ a) (hz : a ≤ z) :
    divg n a μ ≤ divg n z μ := by
  have h : MonotoneOn (fun x ↦ divg n x μ) (Icc a z) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x ↦ der n x - der n μ) (convex_Icc a z)
    · exact fun x _ ↦ (modZ_divg_deriv hn x μ).continuousAt.continuousWithinAt
    · exact fun x _ ↦ (modZ_divg_deriv hn x μ).hasDerivWithinAt
    · rw [interior_Icc]
      intro x hx
      apply sub_nonneg.mpr
      have hs := (mod_s hn).1
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hm (ha.trans hx.1.le) hs.le)
        (by unfold expo; positivity)
  exact h (left_mem_Icc.mpr hz) (right_mem_Icc.mpr hz) hz

private theorem modZ_rpow (hn : 5 ≤ n) {x y : ℝ} (hx : 0 < x) (hy : x/2 ≤ y) :
    y ^ (sig n - 1) ≤ 2 * x ^ (sig n - 1) := by
  apply (Real.rpow_le_rpow_of_nonpos (half_pos hx) hy (by linarith [(mod_s hn).2] :
      sig n - 1 ≤ 0)).trans
  rw [Real.div_rpow hx.le (by norm_num)]
  have hb : (1:ℝ)/2 ≤ (2:ℝ) ^ (sig n - 1) := by
    simpa only [Real.rpow_neg_one, one_div] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
        (show (-1:ℝ) ≤ sig n - 1 by linarith [(mod_s hn).1])
  refine (div_le_div_of_nonneg_left (Real.rpow_nonneg hx.le _) (by norm_num) hb).trans ?_
  exact le_of_eq (by ring)

private theorem modZ_half (hn : 5 ≤ n) {x μ : ℝ} (hμ : μ ≤ 1) (hx : μ ≤ x) (hx5 : x ≤ 5) :
    x / 2 ≤ 1 + alp n * (x - μ) := by
  linarith [mul_le_mul_of_nonneg_right (mod_a hn).1 (sub_nonneg.mpr hx)]

private theorem modZ_d2 (hn : 5 ≤ n) {x y : ℝ} (hx : 0 < x) (hy : x/2 ≤ y) :
    delt n * (expo n * (sig n * y^(sig n - 1)) * alp n * alp n) ≤
      bet n / 2 * (expo n * (sig n * x^(sig n - 1))) := by
  have hs := (mod_s hn).1
  have he : 0 < expo n := by unfold expo; positivity
  have hd := mod_d hn
  have hb := mod_b hn
  calc
    _ = expo n * sig n * (delt n * (alp n)^2 * y^(sig n - 1)) := by ring
    _ ≤ expo n * sig n * (bet n / 4 * (2 * x^(sig n - 1))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (mod_const hn) (modZ_rpow hn hx hy)
        (Real.rpow_nonneg (by linarith) _) (by positivity)) (by positivity)
    _ = _ := by ring

/-- For z at least a, a comparison of the two second derivatives suffices. -/
theorem mod_z {n : ℕ} (hn : 5 ≤ n) {a μ z : ℝ} (ha : 1 < a) (ha5 : a ≤ 5) (hm : 0 ≤ μ)
    (hm1 : μ ≤ 1) (hz : a ≤ z) :
    delt n * divg n (1 + alp n * (a - μ)) 1 ≤ bet n / 2 * divg n z μ := by
  have hma := hm1.trans ha.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (modZ_mono hn hm hma hz)
    (half_pos (mod_b hn)).le)
  let y : ℝ → ℝ := fun x ↦ 1 + alp n * (x - μ)
  let f : ℝ → ℝ := fun x ↦ bet n / 2 * divg n x μ - delt n * divg n (y x) 1
  let g : ℝ → ℝ := fun x ↦ bet n / 2 * (der n x - der n μ) -
    delt n * ((der n (y x) - der n 1) * alp n)
  have hy (x : ℝ) : HasDerivAt y (alp n) x := by
    have h := (((hasDerivAt_id' x).sub_const μ).const_mul (alp n)).const_add 1
    rw [mul_one] at h
    exact h
  have hf (x : ℝ) : HasDerivAt f (g x) x :=
    ((modZ_divg_deriv hn x μ).const_mul (bet n / 2)).sub
      (((modZ_divg_deriv hn (y x) 1).comp x (hy x)).const_mul (delt n))
  have hg : ContinuousOn g (Icc μ a) := by
    have hc : Continuous (der n) :=
      continuous_const.mul (Real.continuous_rpow_const (mod_s hn).1.le)
    have hyc : Continuous y := continuous_iff_continuousAt.mpr fun x ↦ (hy x).continuousAt
    exact (continuous_const.mul (hc.sub continuous_const)).sub
      (continuous_const.mul (((hc.comp hyc).sub continuous_const).mul continuous_const))
      |>.continuousOn
  have hg' : ∀ x ∈ Ioo μ a, ∃ u, HasDerivAt g u x ∧ 0 ≤ u := by
    intro x hx
    have hxp := hm.trans_lt hx.1
    have hyx : x / 2 ≤ y x := modZ_half hn hm1 hx.1.le (hx.2.le.trans ha5)
    have hyp := (half_pos hxp).trans_le hyx
    refine ⟨_, (((modZ_der_deriv n hxp).sub_const (der n μ)).const_mul (bet n / 2)).sub
      (((((modZ_der_deriv n hyp).comp x (hy x)).sub_const (der n 1)).mul_const (alp n)).const_mul
        (delt n)), sub_nonneg.mpr (modZ_d2 hn hxp hyx)⟩
  have h := mod_taylor (f := f) (g := g) hma
    (fun x _ ↦ (hf x).continuousAt.continuousWithinAt) hg (fun x _ ↦ hf x) hg'
  have h0 : f μ = 0 := by simp [f, y, divg]
  have h1 : g μ = 0 := by simp [g, y]
  rw [h0, h1, zero_mul, zero_add, zero_div, zero_mul, zero_add] at h
  exact sub_nonneg.mp h

end Neutral
end

end

/-! ## Moderate -/

section

noncomputable section
namespace Neutral

/-- The scalar divergence estimate on the range of pair densities at most five. -/
theorem scalar_mod {n : ℕ} (hn : 5 ≤ n) {a μ z t W : ℝ}
    (ha : 0 ≤ a) (hm : 0 ≤ μ) (hz : 0 ≤ z) (ht : 0 ≤ t) (hw : 0 ≤ W)
    (hm1 : μ ≤ 1) (he : W*(t+gam n*a) = (2-gam n)*a - bet n*z) (ha5 : a ≤ 5) :
    delt n * divg n (1+alp n*(a-μ)) 1 ≤
      W * (divg n t a + divg n t 1) + bet n / 2 * (divg n z a + divg n z μ) := by
  have hW : 0 ≤ W * (divg n t a + divg n t 1) :=
    mul_nonneg hw (add_nonneg (divg_nonneg hn ht ha) (divg_nonneg hn ht zero_le_one))
  have hb := mod_b hn
  have hza := divg_nonneg hn hz ha
  have hzm := divg_nonneg hn hz hm
  by_cases hp : 0 < (a+μ)/2
  swap
  · have hzero : a-μ = 0 := by linarith
    rw [hzero, mul_zero, add_zero, show divg n 1 1 = 0 by simp [divg], mul_zero]
    exact add_nonneg hW (mul_nonneg (half_pos hb).le (add_nonneg hza hzm))
  have hlow := mod_low hn ha hm hz hp
  rcases le_or_gt ((a+μ)/2) 1 with hmid|hmid
  · exact ((mod_small hn hm1 hp hmid).trans hlow).trans (le_add_of_nonneg_left hW)
  have ha' : 1 < a := by linarith
  rcases le_total a z with haz|haz
  · exact ((mod_z hn ha' ha5 hm hm1 haz).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hza) (half_pos hb).le)).trans
        (le_add_of_nonneg_left hW)
  have hell := (mod_fact hn ha' ha5).trans (mod_hell hn ha' ht hw he haz)
  have hs := (mod_s hn).1
  have hex : 0 < expo n := by unfold expo; positivity
  have hc : 0 ≤ sig n*expo n*bet n/8 := by positivity
  have hpow : ((a+μ)/2)^(1-sig n) ≤ (a+μ)/2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le hmid.le
      (show 1 - sig n ≤ 1 by linarith)
  have hlow' := (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (sq_nonneg (a-μ)) (by positivity) hpow) hc).trans hlow
  refine (mod_up hn (sub_nonneg.mpr (hm1.trans ha'.le))).trans ?_
  refine (mul_le_mul_of_nonneg_left (mod_rat ha' ha5 hm1 hmid) hc).trans ?_
  rw [mul_add, add_comm]
  exact add_le_add hell hlow'

end Neutral
end

end

/-! ## LargeCore -/

section

/-! # Interpolation and reduction of the large scalar estimate -/

namespace Neutral

variable {n : ℕ} {a μ z t W : ℝ}

/-- A uniform lower bound on the real power increment for the binomial estimate. -/
theorem large_shift (hn : 5 ≤ n) (ha5 : 5 ≤ a) :
    3 / (2 * (n : ℝ)) ≤ a ^ sig n - 1 := by
  have ha : 0 < a := by linarith
  have hlog : 3 / 2 ≤ Real.log a := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ)^2 / 5)
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
    norm_num at h
    exact le_trans (by linarith [Real.log_two_gt_d9] : 3 / 2 ≤ Real.log 5)
      (Real.log_le_log (by norm_num) ha5)
  refine le_trans ?_ (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ha (sig n)))
  rw [Real.log_rpow ha, show 3 / (2 * (n : ℝ)) = sig n * (3 / 2) by unfold sig; ring]
  exact mul_le_mul_of_nonneg_left hlog (mod_s hn).1.le

private theorem large_interp (hn : 5 ≤ n) (ha5 : 5 ≤ a) (hm : 0 ≤ μ) (hm1 : μ ≤ 1)
    (hend : divg n (1+a/2) 1 ≤ divg n a 1 / 2) :
    delt n * divg n (1+alp n*(a-μ)) 1 ≤ alp n * divg n a 1 := by
  have ha : 0 < a := by linarith
  have hap : 0 ≤ alp n := by linarith [(mod_a hn).1]
  have had : 0 ≤ a - μ := by linarith
  have he : 1 ≤ expo n := by unfold expo; linarith [(mod_s hn).1]
  have hd : delt n ≤ 1 := by
    have hg := (mod_g hn).1
    unfold delt
    rw [div_le_iff₀ (by positivity : (0:ℝ) < 2 + 7 * gam n / 5)]
    linarith
  have hhalf : 0 ≤ divg n (1+a/2) 1 := by
    have h := one_add_mul_self_le_rpow_one_add (show -1 ≤ a/2 by linarith) he
    simp only [divg, der, pot, Real.one_rpow]
    linarith
  let r := 2 * alp n * (a-μ) / a
  have hr : 0 ≤ r := by unfold r; positivity
  have hr' : r ≤ 2 * alp n := by
    unfold r
    rw [div_le_iff₀ ha]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hs : 0 ≤ 1 - r := by linarith [(mod_a hn).2]
  have heq : r * (1+a/2) + (1-r)*1 = 1+alp n*(a-μ) := by
    unfold r
    field_simp
    ring
  have hint : divg n (1+alp n*(a-μ)) 1 ≤ r * divg n (1+a/2) 1 := by
    have h := (convexOn_rpow he).2 (show 1+a/2 ∈ Set.Ici (0:ℝ) by
        exact show (0:ℝ) ≤ 1+a/2 by linarith)
      (show (1:ℝ) ∈ Set.Ici (0:ℝ) from Set.mem_Ici.mpr zero_le_one) hr hs (by ring)
    simp only [smul_eq_mul, Real.one_rpow] at h
    rw [heq] at h
    simp only [divg, der, pot, Real.one_rpow]
    linear_combination h + expo n * heq
  refine (mul_le_mul_of_nonneg_left hint (mod_d hn).le).trans ?_
  calc
    _ ≤ 1 * (r * divg n (1+a/2) 1) :=
        mul_le_mul_of_nonneg_right hd (mul_nonneg hr hhalf)
    _ ≤ 2 * alp n * (divg n a 1 / 2) := by
        rw [one_mul]
        exact mul_le_mul hr' hend hhalf (by positivity)
    _ = _ := by ring

/-- Combining the bounds on the two incoming divergences by the occupation identity. -/
theorem large_finish (hn : 5 ≤ n) (hm : 0 ≤ μ) (hw : 0 ≤ W) (hm1 : μ ≤ 1)
    (he : W*(t+gam n*a) = (2-gam n)*a - bet n*z) (ha5 : 5 ≤ a)
    (hend : divg n (1+a/2) 1 ≤ divg n a 1 / 2)
    (htest : alp n / (2-gam n) * expo n * (a ^ sig n - 1) * (t + gam n * a) ≤
      divg n t a + divg n t 1)
    (hztest : 2 * (alp n / (2-gam n) * expo n * (a ^ sig n - 1)) * z -
      sig n * (pot n a - 1) ≤ divg n z a + divg n z μ) :
    delt n * divg n (1+alp n*(a-μ)) 1 ≤
      W * (divg n t a + divg n t 1) + bet n / 2 * (divg n z a + divg n z μ) := by
  have ha : 0 < a := by linarith
  have hga : 0 < 2-gam n := by linarith [(mod_g hn).2]
  have hs : 0 ≤ sig n := (mod_s hn).1.le
  have hpot : 1 ≤ pot n a :=
    Real.one_le_rpow (by linarith) (show 0 ≤ expo n by unfold expo; positivity)
  have hb : bet n / 2 ≤ alp n := by unfold bet alp; linarith [(mod_g hn).1]
  let l := alp n / (2-gam n) * expo n * (a ^ sig n - 1)
  have hl : l * ((2-gam n)*a) = alp n * expo n * (a ^ sig n - 1) * a := by
    unfold l
    field_simp
  have hform : divg n a 1 = expo n * (a ^ sig n - 1) * a - sig n * (pot n a - 1) := by
    simp only [divg, pot, der, expo, Real.one_rpow, Real.rpow_add ha, Real.rpow_one]
    ring
  refine (large_interp hn ha5 hm hm1 hend).trans ?_
  rw [hform]
  calc
    _ ≤ l * ((2-gam n)*a) - bet n / 2 * (sig n * (pot n a - 1)) := by
      rw [hl]
      linarith only [mul_le_mul_of_nonneg_right hb (mul_nonneg hs (sub_nonneg.mpr hpot))]
    _ = W * (l * (t + gam n*a)) + bet n / 2 * (2*l*z - sig n * (pot n a - 1)) := by
      linear_combination -l * he
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left htest hw)
      (mul_le_mul_of_nonneg_left hztest (div_nonneg (mod_b hn).le (by norm_num)))

end Neutral

end

/-! ## LargePoly -/

section

noncomputable section
namespace Neutral
open Finset

private def largeBracket (c g : ℝ) (j : ℕ) : ℝ :=
  1 - 2 * ((1+c)/2)^j - (j:ℝ)*c*g

set_option maxHeartbeats 1500000 in
private lemma largeHeadCore (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    let B := largeBracket ((u+3)/(4*u+14)) (1/(u+4))
    let x := 3 / (2*(u+5))+v
    0 ≤ B 1 + (u+5)*x/2*(B 2 + (u+4)*x/3*(B 3 + (u+3)*x/4 * B 4)) := by
  simp only [largeBracket, Nat.cast_ofNat, Nat.cast_one]
  field_simp
  ring_nf
  positivity

private def largeTerm (n : ℕ) (x c g : ℝ) (j : ℕ) : ℝ :=
  ((n+1).choose (j+1) : ℝ) * x^(j+1) * largeBracket c g (j+1)

private lemma largeExpansion (n : ℕ) (x c g : ℝ) :
    (1+x)^(n+1)+1-2*(1+((1+c)/2)*x)^(n+1)-
      ((n:ℝ)+1)*g*c*x*(1+x)^n =
    ∑ j ∈ range (n+1), largeTerm n x c g j := by
  simp only [add_comm (1:ℝ), add_pow, one_pow, mul_one]
  simp only [sum_range_succ' _ (n+1), pow_zero, Nat.choose_zero_right, Nat.cast_one,
    mul_one, mul_add, mul_sum]
  rw [add_assoc, one_add_one_eq_two, add_sub_add_right_eq_sub, ← sum_sub_distrib,
    ← sum_sub_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  have h : ((n:ℝ)+1) * n.choose j = ((n+1).choose (j+1):ℝ) * (j+1 : ℕ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n j
  unfold largeTerm largeBracket
  rw [mul_pow, add_comm c 1, pow_succ x]
  linear_combination -(g*c*x*x^j) * h

private lemma largeNext {m j : ℕ} (h : j ≤ m) :
    (m.choose (j+1):ℝ) = (m.choose j:ℝ)*((m:ℝ)-j)/((j:ℝ)+1) := by
  apply (eq_div_iff (by positivity : (j:ℝ)+1 ≠ 0)).mpr
  rw [← Nat.cast_sub h]
  exact_mod_cast Nat.choose_succ_right_eq m j

private lemma largeHeadEq {n : ℕ} (hn : 5 ≤ n) (x c g : ℝ) :
    ∑ j ∈ range 4, largeTerm n x c g j =
      ((n:ℝ)+1)*x*(largeBracket c g 1 + (n:ℝ)*x/2*(largeBracket c g 2 +
        ((n:ℝ)-1)*x/3*(largeBracket c g 3 + ((n:ℝ)-2)*x/4 * largeBracket c g 4))) := by
  norm_num only [sum_range_succ, sum_range_zero, largeTerm, Nat.reduceAdd]
  rw [largeNext (m:=n+1) (j:=3) (by omega), largeNext (m:=n+1) (j:=2) (by omega),
    largeNext (m:=n+1) (j:=1) (by omega)]
  norm_num only [Nat.choose_one_right, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  ring

private lemma largeHead {n : ℕ} (hn : 5 ≤ n) {x : ℝ} (hx : 3/(2*(n:ℝ)) ≤ x) :
    0 ≤ ∑ j ∈ range 4, largeTerm n x (alp n/(2-gam n)) (gam n) j := by
  have hn' : 5 ≤ (n:ℝ) := by exact_mod_cast hn
  have hx' : 0 ≤ x := le_trans (by positivity) hx
  rw [largeHeadEq hn]
  refine mul_nonneg (by positivity) ?_
  have h := largeHeadCore ((n:ℝ)-5) (x - 3/(2*(n:ℝ))) (by linarith) (by linarith)
  have hg : 1 / ((n:ℝ)-5+4) = gam n := by unfold gam; ring
  have hc : ((n:ℝ)-5+3) / (4*((n:ℝ)-5)+14) = alp n/(2-gam n) := by
    have hp : 0 < (n:ℝ)-1 := by linarith
    have hq : 0 < 4*((n:ℝ)-5)+14 := by linarith
    have hr : 0 < 2-1/((n:ℝ)-1) := by
      rw [sub_pos, div_lt_iff₀ hp]; linarith
    unfold alp gam
    rw [eq_div_iff hr.ne']
    field_simp
    ring
  rw [hc, hg] at h
  simp only [sub_add_cancel,
    show (n:ℝ)-5+4 = (n:ℝ)-1 by ring, show (n:ℝ)-5+3 = (n:ℝ)-2 by ring,
    add_sub_cancel] at h
  exact h

private lemma largeTail {n j : ℕ} (hn : 5 ≤ n) (hj : 4 ≤ j) (hj' : j ≤ n)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ largeTerm n x (alp n/(2-gam n)) (gam n) j := by
  have hn' : 5 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < (n:ℝ)-1 := by linarith
  have hg : 0 ≤ gam n := by unfold gam; positivity
  have hg' : gam n ≤ 1/4 := by
    unfold gam
    rw [div_le_iff₀ hp]
    linarith
  have hq : 0 < 2-gam n := by linarith
  let c := alp n/(2-gam n)
  have hc : 0 ≤ c := div_nonneg (by unfold alp; linarith) hq.le
  have hc' : c ≤ 1/4 := (div_le_iff₀ hq).mpr (by unfold alp; linarith)
  have hcg : (↑(j+1) : ℝ)*gam n ≤ 3/2 := by
    unfold gam
    rw [← mul_div_assoc, div_le_iff₀ hp, Nat.cast_add, Nat.cast_one]
    have : (j:ℝ) ≤ n := by exact_mod_cast hj'
    linarith
  have hcgj : (↑(j+1) : ℝ)*c*gam n ≤ 3/2*(1/4) := by
    rw [mul_right_comm]
    exact mul_le_mul hcg hc' hc (by norm_num)
  have hpow : ((1+c)/2)^(j+1) ≤ (5/8:ℝ)^3 := by
    exact (pow_le_pow_of_le_one (by positivity : 0 ≤ (1+c)/2)
      (by linarith) (by omega : 3 ≤ j+1)).trans
      (pow_le_pow_left₀ (by positivity) (by linarith) 3)
  refine mul_nonneg (by positivity) ?_
  change 0 ≤ 1 - 2 * ((1+c)/2)^(j+1) - (↑(j+1) : ℝ)*c*gam n
  linarith only [hpow, hcgj]

theorem large_poly {n : ℕ} (hn : 5 ≤ n) {x : ℝ} (hx : 3 / (2*(n:ℝ)) ≤ x) :
    0 ≤ (1+x)^(n+1)+1-2*(1+((1+alp n/(2-gam n))/2)*x)^(n+1)-
      ((n:ℝ)+1)*gam n*(alp n/(2-gam n))*x*(1+x)^n := by
  rw [largeExpansion]
  refine (largeHead hn hx).trans (sum_le_sum_of_subset_of_nonneg
    (range_mono (by omega)) ?_)
  intro j hj hj'
  rw [mem_range] at hj hj'
  exact largeTail hn (by omega) (by omega) (le_trans (by positivity) hx)

end Neutral
end

end

/-! ## LargeYoung -/

section

namespace Neutral

theorem large_young {n : ℕ} (hn : 5 ≤ n) {a t : ℝ} (ha : 5 ≤ a) (ht : 0 ≤ t)
    (hpoly : 0 ≤ (1+(a ^ sig n - 1))^(n+1)+1-2*(1+((1+alp n/(2-gam n))/2)*(a ^ sig n - 1))^(n+1)-
      ((n:ℝ)+1)*gam n*(alp n/(2-gam n))*(a ^ sig n - 1)*(1+(a ^ sig n - 1))^n) :
    alp n / (2 - gam n) * expo n * (a ^ sig n - 1) * (t + gam n*a) ≤
      divg n t a + divg n t 1 := by
  let c := alp n / (2 - gam n)
  let A := a ^ sig n
  let u := 1 + (1 + c) / 2 * (A - 1)
  have hn' : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : 0 < (n : ℝ) := lt_of_lt_of_le (by norm_num) hn'
  have hn₁ : 1 ≤ (n : ℝ) - 1 := by linarith
  have hg : gam n ≤ 1 := div_le_one_of_le₀ hn₁ (zero_le_one.trans hn₁)
  have hc : 0 ≤ c := div_nonneg (div_nonneg (sub_nonneg.mpr hg) zero_le_two)
    (sub_nonneg.mpr (hg.trans one_le_two))
  have ha₁ : 1 ≤ a := (by norm_num : (1:ℝ) ≤ 5).trans ha
  have hA : 1 ≤ A := Real.one_le_rpow ha₁ (one_div_nonneg.mpr hn₀.le)
  have hu : 0 ≤ u := add_nonneg zero_le_one
    (mul_nonneg (div_nonneg (add_nonneg zero_le_one hc) zero_le_two) (sub_nonneg.mpr hA))
  have hp : 1 < expo n := lt_add_of_pos_right 1 (one_div_pos.mpr hn₀)
  have hpq : (expo n).HolderConjugate (n+1 : ℝ) :=
    Real.holderConjugate_iff.mpr ⟨hp, by simp [expo, sig, field]⟩
  have hy := Real.young_inequality_of_nonneg ht hu hpq
  rw [← Nat.cast_add_one, Real.rpow_natCast, Nat.cast_add_one] at hy
  have hnp : (n : ℝ) + 1 = n * expo n := by simp [expo, sig, field]
  have hnq := add_pos hn₀ zero_lt_one
  have hy' : ((n : ℝ)+1)*(t*u) ≤ n*t^expo n + u^(n+1) :=
    calc
      _ ≤ ((n : ℝ)+1)*(t^expo n / expo n + u^(n+1) / ((n:ℝ)+1)) :=
        mul_le_mul_of_nonneg_left hy hnq.le
      _ = _ := (mul_add _ _ _).trans (congrArg₂ (· + ·)
        ((congrArg (· * (t^expo n / expo n)) hnp).trans
        ((mul_assoc _ _ _).trans (congrArg ((n:ℝ) * ·)
          (mul_div_cancel₀ _ (zero_lt_one.trans hp).ne'))))
        (mul_div_cancel₀ _ hnq.ne'))
  have hna : (0:ℝ) < a := zero_lt_one.trans_le ha₁
  have hpa : pot n a = a * A :=
    (Real.rpow_add hna 1 (sig n)).trans (congrArg (· * A) (Real.rpow_one a))
  have hroot : (1+(A-1))^n = a :=
    (congrArg (· ^ n) (add_sub_cancel _ _)).trans
      ((congrArg (fun e : ℝ => (a^e)^n) (one_div (n:ℝ))).trans
        (Real.rpow_inv_natCast_pow hna.le (Nat.ne_of_gt (by omega))))
  have hroot' : (1+(A-1))^(n+1) = a * A :=
    (pow_succ _ _).trans (congrArg₂ (· * ·) hroot (add_sub_cancel _ _))
  have hp' : 0 ≤ a * A + 1 - 2*u^(n+1) - ((n:ℝ)+1)*gam n*c*(A-1)*a :=
    (congrArg₂ (fun x y : ℝ ↦ x + 1 - 2*u^(n+1) - ((n:ℝ)+1)*gam n*c*(A-1)*y)
      hroot' hroot) ▸ hpoly
  have hd : divg n t a = t ^ expo n - a*A - expo n * A * (t-a) :=
    congrArg (fun x ↦ t ^ expo n - x - expo n * A * (t-a)) hpa
  have hd₁ : divg n t 1 = t ^ expo n - 1 - expo n * 1 * (t-1) :=
    congrArg₂ (fun x y : ℝ ↦ t ^ expo n - x - expo n * y * (t-1))
      (Real.one_rpow _) (Real.one_rpow _)
  rw [hd, hd₁, ← mul_le_mul_iff_right₀ hn₀]
  simp only [u] at hy' hp'
  linear_combination 2 * hy' + hp' +
    (a*A + 1 - gam n*c*(A-1)*a - 2*t*(1+(1+c)/2*(A-1))) * hnp

end Neutral

end

/-! ## LargeEndpoint -/

section

namespace Neutral
open Real

private lemma endpoint_log :
    7 * log (7 / 2) ≤ 5 * log 5 + 3 / 4 := by
  have he : 27 / 10 ≤ exp 1 := by linarith [exp_one_gt_d9]
  have h : (7 / 2 : ℝ)^28 ≤ 5^20 * (exp 1)^3 := by
    calc
      _ ≤ 5^20 * (27 / 10 : ℝ)^3 := by norm_num
      _ ≤ _ := by gcongr
  have hl := Real.log_le_log (by positivity) h
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_pow, Real.log_exp] at hl
  push_cast at hl
  linarith

private lemma endpoint_support (x y s : ℝ) (hx : 0 < x) (hy : 0 < y) :
    ((log x - log y) * s + 1) * y ^ s ≤ x ^ s := by
  rw [rpow_def_of_pos hx, rpow_def_of_pos hy]
  calc
    _ ≤ exp ((log x - log y) * s) * exp (log y * s) :=
      mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (exp_pos _).le
    _ = _ := by rw [← exp_add]; congr 1; ring

private lemma endpoint_base {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1 / 5) :
    0 ≤ (5 : ℝ)^(1+s) - 2 * (7 / 2 : ℝ)^(1+s) + 2 + s := by
  have hb : (7 / 2 : ℝ) ^ s ≤ 4 / 3 := by
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 7 / 2) hs').trans ?_
    apply le_of_pow_le_pow_left₀ (show (5 : ℕ) ≠ 0 by decide) (by norm_num)
    rw [← Real.rpow_mul_natCast (by norm_num)]
    norm_num
  have h5 := endpoint_support 5 (7 / 2) s (by norm_num) (by norm_num)
  have h1 := endpoint_support 1 (7 / 2) s (by norm_num) (by norm_num)
  rw [Real.one_rpow, Real.log_one] at h1
  have hlog := mul_le_mul_of_nonneg_right endpoint_log
    (show 0 ≤ s * (7 / 2 : ℝ) ^ s by positivity)
  rw [rpow_add (by norm_num : (0 : ℝ) < 5), rpow_add (by norm_num : (0 : ℝ) < 7 / 2),
    Real.rpow_one, Real.rpow_one]
  linarith only [h5, h1, hlog, mul_le_mul_of_nonneg_left hb hs]

private lemma endpoint_mono {s : ℝ} (hs : 0 ≤ s) :
    MonotoneOn (fun x : ℝ ↦ x^(1+s) - 2 * (1+x/2)^(1+s)) (Set.Ici 5) := by
  have hder (x : ℝ) : HasDerivAt (fun y : ℝ ↦ y^(1+s) - 2 * (1+y/2)^(1+s))
      ((1+s) * (x^s - (1+x/2)^s)) x := by
    have hp : 1 ≤ 1+s := by linarith
    have h := (Real.hasDerivAt_rpow_const (x := x) (Or.inr hp)).sub
      (((((hasDerivAt_id' x).div_const 2).const_add 1).rpow_const
        (Or.inr hp)).const_mul 2)
    convert h using 1
    rw [show 1+s-1=s by ring]
    ring
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
    (f' := fun x : ℝ ↦ (1+s) * (x^s - (1+x/2)^s))
  · exact fun x _ ↦ (hder x).continuousAt.continuousWithinAt
  · exact fun x _ ↦ (hder x).hasDerivWithinAt
  · intro x hx
    have hx' : 5 ≤ x := interior_subset hx
    exact mul_nonneg (by positivity) (sub_nonneg.mpr
      (Real.rpow_le_rpow (by linarith) (by linarith) hs))

theorem large_endpoint {n : ℕ} (hn : 5 ≤ n) {a : ℝ} (ha5 : 5 ≤ a) :
    divg n (1+a/2) 1 ≤ divg n a 1 / 2 := by
  have hs : 0 ≤ sig n := by unfold sig; positivity
  have hs' : sig n ≤ 1 / 5 := by
    unfold sig
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn)
  have hm := endpoint_mono hs (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ha5) ha5
  change 5 ^ (1+sig n) - 2 * (1+5/2 : ℝ)^(1+sig n) ≤ _ at hm
  rw [show (1+5/2 : ℝ) = 7/2 by norm_num] at hm
  simp only [divg, pot, der, expo, Real.one_rpow]
  linarith only [hm, endpoint_base hs hs']

end Neutral

end

/-! ## LargeZ -/

section

noncomputable section
namespace Neutral

theorem large_z {n : ℕ} (hn : 5 ≤ n) {a μ z : ℝ} (ha : 5 ≤ a) (hm : 0 ≤ μ)
    (hz : 0 ≤ z) (hm1 : μ ≤ 1) :
    2 * (alp n / (2 - gam n) * expo n * (a ^ sig n - 1)) * z - sig n * (pot n a - 1)
      ≤ divg n z a + divg n z μ := by
  have hn' : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have ha0 : 0 ≤ a := by linarith
  have hs : 0 ≤ sig n := by unfold sig; positivity
  have hp : 0 ≤ expo n := by unfold expo; positivity
  have hg : gam n ≤ 1 := by
    unfold gam
    exact (div_le_iff₀ (by linarith : 0 < (n : ℝ) - 1)).mpr (by linarith)
  have hc : 2 * (alp n / (2 - gam n)) ≤ 1 := by
    rw [← mul_div_assoc, div_le_iff₀ (by linarith : 0 < 2 - gam n)]
    unfold alp
    linarith
  have hslope := mul_nonneg hp (sub_nonneg.mpr
    (Real.one_le_rpow (by linarith : 1 ≤ a) hs))
  have hcut := mul_le_mul_of_nonneg_right hc (mul_nonneg hslope hz)
  have hcomp (x : ℝ) : divg n x 1 - divg n x a =
      expo n * (a ^ sig n - 1) * x - sig n * (pot n a - 1) := by
    rw [divg_formula hn (by norm_num : (0 : ℝ) ≤ 1), divg_formula hn ha0]
    have h1 : pot n 1 = 1 := by simp [pot]
    rw [h1]
    simp only [der, Real.one_rpow]
    ring
  have hza := divg_nonneg hn hz ha0
  rcases le_total z 1 with h | h
  · have hstep := mul_le_mul_of_nonneg_left h hslope
    have h1 : divg n 1 1 = 0 := by simp [divg]
    linarith only [hcut, hstep, h1, hcomp 1, divg_nonneg hn zero_le_one ha0,
      hza, divg_nonneg hn hz hm]
  · have hder : der n μ ≤ der n 1 := by
      simp only [der, Real.one_rpow]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_one hm hm1 hs) hp
    have hmon : divg n z 1 ≤ divg n z μ := by
      have hstep := mul_nonneg (sub_nonneg.mpr hder) (sub_nonneg.mpr h)
      have h1 := divg_nonneg hn zero_le_one hm
      unfold divg at h1 ⊢
      linarith only [h1, hstep]
    linarith only [hcut, hmon, hcomp z, hza]

end Neutral
end

end

/-! ## Large -/

section

/-! # Pair-layer estimate for large arguments -/

namespace Neutral

/-- The two sources of incoming entropy dominate the singleton entropy when
the normalized occupation density at the pair is at least five. -/
theorem scalar_large {n : ℕ} (hn : 5 ≤ n) {a μ z t W : ℝ} (_ha : 0 ≤ a) (hm : 0 ≤ μ)
    (hz : 0 ≤ z) (ht : 0 ≤ t) (hw : 0 ≤ W) (hm1 : μ ≤ 1)
    (he : W*(t+gam n*a) = (2-gam n)*a - bet n*z) (ha5 : 5 ≤ a) :
    delt n * divg n (1+alp n*(a-μ)) 1 ≤
      W * (divg n t a + divg n t 1) + bet n / 2 * (divg n z a + divg n z μ) := by
  have hshift := large_shift hn ha5
  have hp := large_poly hn hshift
  have htest := large_young hn ha5 ht hp
  have hztest := large_z hn ha5 hm hz hm1
  exact large_finish hn hm hw hm1 he ha5 (large_endpoint hn ha5) htest hztest

end Neutral

end

/-! ## Main -/

section

namespace Neutral
open scoped Classical

/-- The two ranges in the pair-layer scalar estimate meet at five. -/
private theorem scalar_estimate {n : ℕ} (hn : 5 ≤ n) {a μ z t W : ℝ}
    (ha : 0 ≤ a) (hm : 0 ≤ μ) (hz : 0 ≤ z) (ht : 0 ≤ t) (hw : 0 ≤ W)
    (hm1 : μ ≤ 1) (he : W*(t+gam n*a) = (2-gam n)*a - bet n*z) :
    delt n * divg n (1+alp n*(a-μ)) 1 ≤
      W * (divg n t a + divg n t 1) + bet n / 2 * (divg n z a + divg n z μ) :=
  (le_total a 5).elim (scalar_mod hn ha hm hz ht hw hm1 he)
    (scalar_large hn ha hm hz ht hw hm1 he)

/-- A dispersed mutant cannot reach the neutral benchmark against well-mixed residents. -/
theorem graph_against_complete {n : ℕ} (hn : 2 ≤ n) {G : Graph n}
    (hG : G.Connected) (hne : G ≠ ⊤) : (∑ i : Fin n, fix G ⊤ {i}) < 1 := by
  by_cases hsmall : n ≤ 4
  · exact small_uniform_lt hn hsmall hG hne
  have h5 : 5 ≤ n := by omega
  by_contra! hbad
  obtain ⟨g, u, v, hg, h0, hf, ho, hv, h1, hm, hs⟩ :=
    normalized_occupation h5 hG hbad (fun h ↦ singleton_balance h5 hG h)
  have hp := pair_balance h5 hG ho
  have htotal := total_loss h5 hG hg h0 hf hv ho
  rw [layers h5 hG h0 h1] at htotal
  have hpair := pair_estimate h5 hG hg h1 hm hs hp (scalar_estimate h5)
  have hextra := extra_pos h5 hG hne hg hf hp
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  linarith only [hextra, htotal, mul_le_mul_of_nonneg_left hpair (sub_nonneg.mpr hn'.le)]

end Neutral

namespace NeutralCompleteGraph

open scoped ENNReal

/-- If a neutral mutant disperses on a connected noncomplete graph $G$ while the residents
use the complete graph $K_n$, is $\rho(G,K_n)<1/n$? -/
theorem fixationProbability_lt_complete (n : ℕ) (hn : 2 ≤ n)
    (G : SimpleGraph (Fin n)) (hG : G.Connected) (hne : G ≠ ⊤) :
    MoranProcess.uniformFixationProbability ⊤ G 1 < 1 / (n : ℝ≥0∞) := by
  exact Neutral.uniform_of_lt hn _ _ (Neutral.graph_against_complete hn hG hne)

/-- If a neutral mutant disperses on the complete graph $K_n$ while the residents
use a connected noncomplete graph $G$, is $\rho(K_n,G)>1/n$? -/
theorem complete_lt_fixationProbability (n : ℕ) (hn : 2 ≤ n)
    (G : SimpleGraph (Fin n)) (hG : G.Connected) (hne : G ≠ ⊤) :
    1 / (n : ℝ≥0∞) < MoranProcess.uniformFixationProbability G ⊤ 1 := by
  exact Neutral.complete_invades n hn G hG hne

end NeutralCompleteGraph

#print axioms NeutralCompleteGraph.fixationProbability_lt_complete
#print axioms NeutralCompleteGraph.complete_lt_fixationProbability

end
