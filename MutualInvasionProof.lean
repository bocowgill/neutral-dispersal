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
# Mutual invasion for isomorphic regular dispersal graphs
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal

/-! ## States, neutral reproduction and drift -/

section

open scoped ENNReal NNReal

noncomputable section
namespace Invasion
open scoped Classical
variable {n : ℕ}

abbrev State (n : ℕ) := Finset (Fin n)
abbrev Graph (n : ℕ) := SimpleGraph (Fin n)

def nbr (G : Graph n) (i : Fin n) : State n :=
  Finset.univ.filter fun j ↦ G.Adj i j

/-- The auxiliary notation takes the mutant graph first. The original Moran API
takes the resident graph first. -/
def fix (A B : Graph n) (S : State n) : ℝ :=
  (MoranProcess.fixationProbability B A 1 S).toReal

/-- A neutral birth from parent v to target w. -/
def move (S : State n) (v w : Fin n) : State n :=
  if v ∈ S then insert w S else S.erase w

/-- Drift summed over ordered reproduction edges. When both graphs have the
same positive degree this scales the expected increment by a fixed factor. -/
def drift (A B : Graph n) (U : State n → ℝ) (S : State n) : ℝ :=
  ∑ v, ∑ w ∈ nbr (if v ∈ S then A else B) v, (U (move S v w) - U S)

abbrev GroupId := Fin 4

end Invasion
end

end

/-! ## A first-step equation for eventual fixation -/

section

open scoped ENNReal NNReal
open Filter Topology MoranProcess

noncomputable section
namespace Invasion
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

end Invasion
end

end

/-! ## Comparison by the maximum principle -/

section

noncomputable section
namespace Invasion
open scoped Classical ENNReal
variable {n d : ℕ}

lemma card_nbr {G : Graph n} (hd : G.IsRegularOfDegree d) (v : Fin n) :
    (nbr G v).card = d := by
  have h : nbr G v = G.neighborFinset v := by ext w; simp [nbr]
  rw [h]
  exact hd v

private lemma drift_fix (hn : 2 ≤ n) {A B : Graph n} (ha : A.Connected) (hb : B.Connected)
    (hd : A.IsRegularOfDegree d) (he : B.IsRegularOfDegree d) (S : State n) :
    drift A B (fix A B) S = 0 := by
  by_cases h₀ : S = ∅
  · simp [drift, move, h₀]
  by_cases h₁ : S = Finset.univ
  · simp [drift, move, h₁]
  have cn (v : Fin n) : (nbr (if v ∈ S then A else B) v).card = d := by
      by_cases hv : v ∈ S
      · rw [ite_eq_left hv, card_nbr hd]
      · rw [ite_eq_right hv, card_nbr he]
  have h := fix_real_step hn ha hb S h₀ h₁
  simp only [cn, ← Finset.sum_div] at h
  have hpos : (0:ℝ) < d := by
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
    obtain ⟨i⟩ := ‹Nontrivial (Fin n)›.to_nonempty
    obtain ⟨j, hj⟩ := ha.preconnected.exists_adj_of_nontrivial i
    rw [← card_nbr hd i]
    exact_mod_cast Finset.card_pos.mpr (show (nbr A i).Nonempty from
      ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩)
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have ht := (eq_div_iff hpos.ne').mp ((eq_div_iff hn'.ne').mp h)
  simp only [drift, move, Finset.sum_sub_distrib, Finset.sum_const, cn,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith only [ht]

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

/-- A subharmonic function on this finite state space takes its maximum on
the absorbing states. Among maximizers, choose one with the fewest mutants. -/
private theorem maximum_principle {A B : Graph n} (hb : B.Connected)
    {U : State n → ℝ} (hd : ∀ S, 0 ≤ drift A B U S)
    (h₀ : U ∅ ≤ 0) (h₁ : U Finset.univ ≤ 0) (T : State n) : U T ≤ 0 := by
  obtain ⟨W, _, hw⟩ := Finset.exists_max_image Finset.univ U Finset.univ_nonempty
  let M := Finset.univ.filter fun R : State n ↦ U R = U W
  have hw' : W ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  obtain ⟨S, hs, hmin⟩ := Finset.exists_min_image M Finset.card ⟨W, hw'⟩
  have he : U S = U W := (Finset.mem_filter.mp hs).2
  have hmax (R) : U R ≤ U S := (hw R (Finset.mem_univ _)).trans_eq he.symm
  refine (hmax T).trans ?_
  by_cases hs₀ : S = ∅
  · exact hs₀.symm ▸ h₀
  by_cases hs₁ : S = Finset.univ
  · exact hs₁.symm ▸ h₁
  obtain ⟨i, hi, j, hj, hji⟩ := death_edge hb hs₀ hs₁
  have hstrict : U (S.erase i) < U S := by
    refine lt_of_le_of_ne (hmax _) fun heq ↦ ?_
    exact (Finset.card_erase_lt_of_mem hi).not_ge
      (hmin _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.trans he⟩))
  have hmem : i ∈ nbr (if j ∈ S then A else B) j :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [ite_eq_right (Finset.mem_compl.mp hj)]⟩
  refine False.elim ((hd S).not_gt ?_)
  exact Finset.sum_neg' (fun _ _ ↦ Finset.sum_nonpos fun _ _ ↦ sub_nonpos.mpr (hmax _))
    ⟨j, Finset.mem_univ _, Finset.sum_neg' (fun _ _ ↦ sub_nonpos.mpr (hmax _))
      ⟨i, hmem, by simpa only [move, ite_eq_right (Finset.mem_compl.mp hj)] using
        sub_neg.mpr hstrict⟩⟩

/-- Compare a potential with the actual finite-horizon supremum. -/
theorem comparison (hn : 2 ≤ n) {A B : Graph n} (ha : A.Connected) (hb : B.Connected)
    (hd : A.IsRegularOfDegree d) (he : B.IsRegularOfDegree d) (U : State n → ℝ)
    (hu : ∀ S, 0 ≤ drift A B U S) (h₀ : U ∅ = 0) (T : State n) :
    U T ≤ U Finset.univ * fix A B T := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  apply sub_nonpos.mp
  refine maximum_principle (A := A) hb (U := fun S ↦ U S - U Finset.univ * fix A B S)
    (fun S ↦ ?_) (by simp [h₀, fix]) (by simp [fix]) T
  have h : drift A B (fun R ↦ U R - U Finset.univ * fix A B R) S =
      drift A B U S - U Finset.univ * drift A B (fix A B) S := by
    simp only [drift, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h, drift_fix hn ha hb hd he, mul_zero, sub_zero]
  exact hu S

/-- Convert a bound on the sum of singleton values into a uniform result. -/
lemma uniform_lower {A B : Graph n} (h : 585 / 584 ≤ (∑ i : Fin n, fix A B {i})) :
    (585 / 584 : ℝ≥0∞) / n ≤ MoranProcess.uniformFixationProbability B A 1 := by
  have hf (i : Fin n) (_ : i ∈ Finset.univ) :
      MoranProcess.fixationProbability B A 1 {i} ≠ ∞ :=
    (lt_of_le_of_lt (MoranProcess.fixationProbability_le_one B A 1 {i}) ENNReal.one_lt_top).ne
  rw [MoranProcess.uniformFixationProbability, Fintype.card_fin]
  apply ENNReal.div_le_div_right
  rw [← ENNReal.toReal_le_toReal (by finiteness) (ENNReal.sum_ne_top.mpr hf),
    ENNReal.toReal_sum hf, ENNReal.toReal_div]
  simpa [fix] using h

end Invasion
end

end

/-! ## Four cliques joined by degree-preserving edge exchanges -/

section

noncomputable section
namespace Invasion
open scoped Classical
variable {R : Type} {n : ℕ}

/-- Eight reserved ports and an arbitrary finite set of ordinary sites. -/
abbrev Slot (R : Type) := (GroupId × Bool) ⊕ R
abbrev Point (R : Type) := GroupId × Slot R
abbrev Label (R : Type) (n : ℕ) := Point R ≃ Fin n
abbrev port (j : GroupId) (b : Bool) : Slot R := Sum.inl (j,b)

/-- The two groups are linked in the star with the specified center. -/
abbrev link (h i j : GroupId) : Prop := i ≠ j ∧ (i = h ∨ j = h)

lemma link_symm {h i j : GroupId} (e : link h i j) : link h j i :=
  ⟨Ne.symm e.1, e.2.symm⟩

/-- Each parent has one possible target for every local slot except itself.
For an active port the slot of its partner is redirected to the other group. -/
def target (h : GroupId) (x : Point R) (t : Slot R) : Point R :=
  match x.2 with
  | .inr _ => (x.1, t)
  | .inl (j,b) =>
    if link h x.1 j ∧ t = port j (!b) then (j, port x.1 b) else (x.1,t)

@[simp] lemma target_ordinary (h i : GroupId) (r : R) (t : Slot R) :
    target h (i, .inr r) t = (i,t) := rfl

lemma target_port (h i j : GroupId) (b : Bool) (t : Slot R) :
    target h (i, port j b) t =
      if link h i j ∧ t = port j (!b) then (j, port i b) else (i,t) := rfl

lemma target_bridge {h i j : GroupId} (he : link h i j) (b : Bool) :
    target h ((i, port j b) : Point R) (port j (!b)) = (j, port i b) := by
  simp [target_port, he]

@[simp] lemma target_self (h : GroupId) (x : Point R) : target h x x.2 = x := by
  rcases x with ⟨i, ⟨j,b⟩ | r⟩
  · cases b <;> simp [target, port]
  · rfl

lemma target_injective (h : GroupId) (x : Point R) : Function.Injective (target h x) := by
  rcases x with ⟨i, ⟨j,b⟩ | r⟩
  · intro s t he
    rw [target_port, target_port] at he
    split_ifs at he with hs ht ht
    · exact hs.2.trans ht.2.symm
    · exact False.elim (hs.1.1 (congrArg Prod.fst he.symm))
    · exact False.elim (ht.1.1 (congrArg Prod.fst he))
    · exact congrArg Prod.snd he
  · exact fun _ _ he ↦ congrArg Prod.snd he

private lemma target_back (h i : GroupId) (s t : Slot R)
    (he : target h (i,s) t = (i,t)) : target h (i,t) s = (i,s) := by
  rcases t with ⟨j,b⟩ | r
  · rw [target_port, ite_eq_right]
    rintro ⟨hij, rfl⟩
    have hb := target_bridge (R := R) hij (!b)
    rw [Bool.not_not] at hb
    exact hij.1 (congrArg Prod.fst (he.symm.trans hb))
  · rfl

/-- Adjacency in coordinates, including the exclusion of the parent slot. -/
def linked (h : GroupId) (x y : Point R) : Prop :=
  ∃ t, t ≠ x.2 ∧ target h x t = y

lemma linked_symm (h : GroupId) {x y : Point R} (he : linked h x y) : linked h y x := by
  obtain ⟨t, ht, rfl⟩ := he
  rcases x with ⟨i,s⟩
  by_cases he : target h (i,s) t = (i,t)
  · rw [he]
    exact ⟨s, Ne.symm ht, target_back h i s t he⟩
  rcases s with ⟨j,b⟩ | r
  · rw [target_port] at he
    have hh : link h i j ∧ t = port j (!b) := by
      by_contra hh
      exact he (ite_eq_right hh)
    obtain ⟨hij, rfl⟩ := hh
    rw [target_bridge hij]
    refine ⟨port i (!b), ?_, target_bridge (link_symm hij) b⟩
    cases b <;> simp [port]
  · exact False.elim (he rfl)

def network (l : Label R n) (h : GroupId) : Graph n where
  Adj v w := linked h (l.symm v) (l.symm w)
  symm := ⟨fun _ _ ↦ linked_symm h⟩
  loopless := ⟨fun v he ↦ by
    obtain ⟨t, ht, he⟩ := he
    exact ht (target_injective h _ (he.trans (target_self h _).symm))⟩

@[simp] lemma network_adj (l : Label R n) (h : GroupId) (x y : Point R) :
    (network l h).Adj (l x) (l y) ↔ linked h x y := by
  change linked h (l.symm (l x)) (l.symm (l y)) ↔ _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

lemma network_connected [Nonempty R] (l : Label R n) (h : GroupId) :
    (network l h).Connected := by
  obtain ⟨r⟩ := ‹Nonempty R›
  have home (i : GroupId) (s : Slot R) :
      (network l h).Reachable (l (i,.inr r)) (l (i,s)) := by
    by_cases hs : s = .inr r
    · rw [hs]
    exact SimpleGraph.Adj.reachable ((network_adj _ _ _ _).mpr ⟨s, hs, rfl⟩)
  have all (x : Point R) : (network l h).Reachable (l (h,.inr r)) (l x) := by
    rcases x with ⟨i,s⟩
    by_cases hi : i = h
    · subst i
      exact home _ _
    have ha : (network l h).Adj (l (h,port i true)) (l (i,port h true)) := by
      apply (network_adj _ _ _ _).mpr
      exact ⟨port i false, by simp [port], target_bridge ⟨Ne.symm hi, Or.inl rfl⟩ true⟩
    exact (home _ _).trans (ha.reachable.trans ((home _ _).symm.trans (home _ _)))
  have : Nonempty (Fin n) := ⟨l (h,.inr r)⟩
  constructor
  intro u v
  obtain ⟨x,rfl⟩ := l.surjective u
  obtain ⟨y,rfl⟩ := l.surjective v
  exact (all x).symm.trans (all y)

private lemma label_target_injective (l : Label R n) (h : GroupId) (x : Point R) :
    Function.Injective (fun t ↦ l (target h x t)) :=
  l.injective.comp (target_injective h x)

variable [Fintype R]

lemma network_nbr (l : Label R n) (h : GroupId) (x : Point R) :
    nbr (network l h) (l x) =
    (Finset.univ.erase x.2).image (fun t ↦ l (target h x t)) := by
  ext v
  obtain ⟨y,rfl⟩ := l.surjective v
  simp [nbr, linked]

lemma network_regular (l : Label R n) (h : GroupId) :
    (network l h).IsRegularOfDegree (Fintype.card (Slot R) - 1) := by
  intro u
  obtain ⟨x,rfl⟩ := l.surjective u
  have he : (network l h).neighborFinset (l x) = nbr (network l h) (l x) := by
    ext w
    simp [nbr]
  rw [SimpleGraph.degree, he, network_nbr, Finset.card_image_of_injective _
    (label_target_injective l h x), Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ]

/-- With no change assigned to self replacement we can sum over all slots. -/
lemma network_row (l : Label R n) (h : GroupId) (x : Point R)
    (f : Fin n → ℝ) (hf : f (l x) = 0) :
    ∑ w ∈ nbr (network l h) (l x), f w = ∑ t : Slot R, f (l (target h x t)) := by
  rw [network_nbr, Finset.sum_image (label_target_injective l h x).injOn,
    Finset.sum_erase_eq_sub (Finset.mem_univ _), target_self, hf, sub_zero]

end Invasion
end

end

/-! ## Permutations of the groups and ports -/

section

noncomputable section
namespace Invasion
open scoped Classical
variable {R : Type} {n : ℕ}

def renameSlot (σ : Equiv.Perm GroupId) : Equiv.Perm (Slot R) :=
  Equiv.sumCongr (Equiv.prodCongr σ (Equiv.refl Bool)) (Equiv.refl R)

def renamePoint (σ : Equiv.Perm GroupId) : Equiv.Perm (Point R) :=
  Equiv.prodCongr σ (renameSlot σ)

lemma rename_target (σ : Equiv.Perm GroupId) (h : GroupId) (x : Point R) (t : Slot R) :
    renamePoint σ (target h x t) =
      target (σ h) (renamePoint σ x) (renameSlot σ t) := by
  rcases x with ⟨i, ⟨j,b⟩ | r⟩
  · have eq : (renameSlot σ t = port (σ j) (!b)) ↔ t = port j (!b) := by
      change renameSlot σ t = renameSlot σ (port j (!b)) ↔ _
      rw [Equiv.apply_eq_iff_eq]
    change renamePoint σ (target h (i, port j b) t) =
      target (σ h) (σ i, port (σ j) b) (renameSlot σ t)
    rw [target_port, target_port]
    simp only [link, ne_eq, Equiv.apply_eq_iff_eq, eq]
    split <;> rfl
  · rfl

/-- Relabel both the groups and the local ports. Hence swapping labels 0
and 1 exchanges the two graphs, including all the individual vertices. -/
theorem network_relabel (l : Label R n) (σ : Equiv.Perm GroupId) (h : GroupId) :
    network ((renamePoint σ).trans l) h = network l (σ h) := by
  ext u v
  obtain ⟨x,rfl⟩ := ((renamePoint σ).trans l).surjective u
  obtain ⟨y,rfl⟩ := ((renamePoint σ).trans l).surjective v
  rw [network_adj, Equiv.trans_apply, Equiv.trans_apply, network_adj]
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨renameSlot σ t, (renameSlot σ).injective.ne ht, (rename_target σ h x t).symm⟩
  · rintro ⟨s,hs,he⟩
    obtain ⟨t,rfl⟩ := (renameSlot σ).surjective s
    rw [← rename_target] at he
    exact ⟨t, fun ht ↦ hs (congrArg (renameSlot σ) ht), (renamePoint σ).injective he⟩

end Invasion
end

end

/-! ## Mutant counts and fractions -/

section

noncomputable section
namespace Invasion
open scoped Classical
variable {R : Type} [Fintype R] {n : ℕ}

abbrev width (R : Type) [Fintype R] := Fintype.card (Slot R)

lemma width_pos (R : Type) [Fintype R] : 0 < width R := by
  have : Nonempty (Slot R) := ⟨port 0 true⟩
  exact Fintype.card_pos

def members (l : Label R n) (S : State n) (i : GroupId) : Finset (Slot R) :=
  Finset.univ.filter fun t ↦ l (i,t) ∈ S

@[simp] lemma mem_members (l : Label R n) (S : State n) (i : GroupId) (t : Slot R) :
    t ∈ members l S i ↔ l (i,t) ∈ S := by simp [members]

def count (l : Label R n) (S : State n) (i : GroupId) : ℕ := (members l S i).card

def frac (l : Label R n) (S : State n) (i : GroupId) : ℝ :=
  count l S i / (width R : ℝ)

lemma count_le (l : Label R n) (S : State n) (i : GroupId) : count l S i ≤ width R :=
  (members l S i).card_le_univ

lemma frac_range (l : Label R n) (S : State n) (i : GroupId) :
    frac l S i ∈ Set.Icc (0:ℝ) 1 := by
  unfold frac
  refine ⟨by positivity, (div_le_one (by exact_mod_cast width_pos R)).mpr ?_⟩
  exact_mod_cast count_le l S i

lemma count_pos {l : Label R n} {S : State n} {i : GroupId} {t : Slot R}
    (h : l (i,t) ∈ S) : 0 < count l S i :=
  Finset.card_pos.mpr ⟨t, (mem_members _ _ _ _).mpr h⟩

lemma count_lt {l : Label R n} {S : State n} {i : GroupId} {t : Slot R}
    (h : l (i,t) ∉ S) : count l S i < width R := by
  refine lt_of_le_of_ne (count_le l S i) fun he ↦ ?_
  have he' : members l S i = Finset.univ :=
    (Finset.card_eq_iff_eq_univ _).mp he
  exact h ((mem_members _ _ _ _).mp (he'.symm ▸ Finset.mem_univ t))

@[simp] lemma count_empty (l : Label R n) (i : GroupId) : count l ∅ i = 0 := by
  simp [count, members]

@[simp] lemma count_full (l : Label R n) (i : GroupId) :
    count l Finset.univ i = width R := by simp [count, members, width]

@[simp] lemma frac_empty (l : Label R n) : frac l ∅ = fun _ ↦ 0 := by
  funext i
  simp [frac]

@[simp] lemma frac_full (l : Label R n) : frac l Finset.univ = fun _ ↦ 1 := by
  funext i
  rw [frac, count_full, div_self (by exact_mod_cast (width_pos R).ne')]

lemma count_insert {l : Label R n} {S : State n} {i : GroupId} {t : Slot R}
    (h : l (i,t) ∉ S) : count l (insert (l (i,t)) S) i = count l S i + 1 := by
  have he : members l (insert (l (i,t)) S) i = insert t (members l S i) := by
    ext u
    simp
  rw [count, he, Finset.card_insert_of_notMem (by simpa using h)]
  rfl

lemma count_insert_other (l : Label R n) (S : State n) {i j : GroupId}
    (t : Slot R) (h : j ≠ i) : count l (insert (l (i,t)) S) j = count l S j := by
  have he : members l (insert (l (i,t)) S) j = members l S j := by
    ext u
    simp [h]
  rw [count, he]
  rfl

lemma count_erase {l : Label R n} {S : State n} {i : GroupId} {t : Slot R}
    (h : l (i,t) ∈ S) : count l (S.erase (l (i,t))) i = count l S i - 1 := by
  have he := count_insert (l := l) (S := S.erase (l (i,t))) (i := i) (t := t)
    (Finset.notMem_erase _ _)
  rw [Finset.insert_erase h] at he
  omega

lemma count_erase_other (l : Label R n) (S : State n) {i j : GroupId}
    (t : Slot R) (h : j ≠ i) : count l (S.erase (l (i,t))) j = count l S j := by
  have he : members l (S.erase (l (i,t))) j = members l S j := by
    ext u
    simp [h]
  rw [count, he]
  rfl

end Invasion
end

end

/-! ## A multi-affine score -/

section

noncomputable section
namespace Invasion

/-- A multi-affine interpolation of a strict lower certificate on the four
groups. Its value at full fixation is 584 and the singleton slopes sum to 589. -/
def score (x : GroupId → ℝ) : ℝ :=
  224*x 0 + 81*x 1 + 142*(x 2+x 3) + 23*x 0*x 1
  - 80*x 0*(x 2+x 3) + 64*x 1*(x 2+x 3) - 40*x 2*x 3
  - 20*x 0*x 1*(x 2+x 3) + 40*x 0*x 2*x 3 + 44*x 1*x 2*x 3

/-- Coefficient of a coordinate when the other three are fixed. -/
def slope (x : GroupId → ℝ) : GroupId → ℝ :=
  ![224 + 23*x 1 - 80*(x 2+x 3) - 20*(x 1*x 2) - 20*(x 1*x 3) + 40*(x 2*x 3),
    81 + 23*x 0 + 64*(x 2+x 3) - 20*(x 0*x 2) - 20*(x 0*x 3) + 44*(x 2*x 3),
    142 - 80*x 0 + 64*x 1 - 40*x 3 - 20*(x 0*x 1) + 40*(x 0*x 3) + 44*(x 1*x 3),
    142 - 80*x 0 + 64*x 1 - 40*x 2 - 20*(x 0*x 1) + 40*(x 0*x 2) + 44*(x 1*x 2)]

lemma score_diff (x y : GroupId → ℝ) (i : GroupId) (he : ∀ j, j ≠ i → y j = x j) :
    score y - score x = (y i - x i) * slope x i := by
  fin_cases i <;> simp (disch := decide) [score, slope, he] <;> ring

@[simp] lemma score_zero : score (fun _ ↦ 0) = 0 := by norm_num [score]
@[simp] lemma score_one : score (fun _ ↦ 1) = 584 := by norm_num [score]

lemma slope_sum : ∑ i, slope (fun _ ↦ 0) i = 589 := by
  norm_num [Fin.sum_univ_four, slope]

lemma slope_bound {x : GroupId → ℝ} (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1) (i : GroupId) :
    2 ≤ slope x i ∧ slope x i ≤ 290 := by
  have hp (a b : GroupId) : 0 ≤ x a * x b ∧ x a * x b ≤ 1 :=
    ⟨mul_nonneg (hx _).1 (hx _).1, by
      exact (mul_le_mul_of_nonneg_left (hx b).2 (hx a).1).trans
        (show x a * 1 ≤ 1 by simpa using (hx a).2)⟩
  have ht (a : GroupId) : 0 ≤ x a ∧ x a ≤ 1 := hx a
  fin_cases i <;> norm_num [slope] <;> constructor <;>
    linarith only [ht 0, ht 1, ht 2, ht 3, hp 0 1, hp 0 2, hp 0 3, hp 1 2, hp 1 3, hp 2 3]

end Invasion
end

end

/-! ## A finite inequality on homogeneous groups -/

section

noncomputable section
namespace Invasion
open scoped Classical

/-- Fractions for a configuration of four homogeneous groups. -/
def corner (s : GroupId → Bool) (i : GroupId) : ℝ := if s i then 1 else 0

/-- A lower bound for a single directed bridge contribution when each group
is pure. Charge one unit for each actual change of type. -/
def credit (s : GroupId → Bool) (i j : GroupId) : ℝ :=
  if link (if s i then 0 else 1) i j then
    if s i then
      if s j then 0 else slope (corner s) j - 1
    else
      if s j then -slope (corner s) j - 1 else 0
  else 0

set_option maxHeartbeats 4000000 in
/-- Direct substitution at the sixteen corners. The sum is zero or four. -/
theorem credit_nonneg (s : GroupId → Bool) : 0 ≤ ∑ i, ∑ j, credit s i j := by
  simp only [Fin.sum_univ_four, credit]
  cases h0 : s 0 <;> cases h1 : s 1 <;> cases h2 : s 2 <;> cases h3 : s 3 <;>
    norm_num [link, slope, corner, h0, h1, h2, h3]

end Invasion
end

end

/-! ## The harmonic-number correction -/

section

noncomputable section
namespace Invasion

/-- The increment of k ↦ k H_k is 1 + H_k. -/
private lemma weighted_harmonic_succ (k : ℕ) :
    ((k + 1 : ℕ) : ℝ) * harmonic (k+1) =
      k * (harmonic k : ℝ) + harmonic k + 1 := by
  rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, mul_add,
    mul_inv_cancel₀ (by positivity : ((k+1:ℕ):ℝ) ≠ 0), Nat.cast_add, Nat.cast_one]
  ring

private lemma hmono : Monotone fun k : ℕ ↦ (harmonic k : ℝ) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
  exact le_add_of_nonneg_right (by positivity)

private lemma harmonic_estimate {m : ℕ} (hm : 131072 ≤ m) :
    9600 * (harmonic m : ℝ) ≤ m := by
  have hr : 131072 ≤ (m : ℝ) := by exact_mod_cast hm
  have hp : (0:ℝ) < m := by linarith
  have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < m / 2^17 by positivity)
  rw [Real.log_div hp.ne' (by norm_num), Real.log_pow] at h
  norm_num at h
  linarith only [h, hr, Real.log_two_lt_d9, harmonic_le_one_add_log m]

/-- An absorption-time correction for a clique of size m. The factor 9600
budgets 300 for each of the 32 possible sites affected by edge exchanges. -/
def charge (m k : ℕ) : ℝ :=
  9600 / m * ((m : ℝ) * harmonic m - k * (harmonic k : ℝ) -
    ((m-k : ℕ) : ℝ) * harmonic (m-k))

@[simp] lemma charge_zero (m : ℕ) : charge m 0 = 0 := by simp [charge]
@[simp] lemma charge_full (m : ℕ) : charge m m = 0 := by simp [charge]

lemma charge_succ {m k : ℕ} (hk : k < m) :
    charge m (k+1) - charge m k =
    9600 / m * ((harmonic (m-(k+1)) : ℝ) - harmonic k) := by
  have ht := weighted_harmonic_succ (m - (k+1))
  rw [show m-(k+1)+1=m-k by omega] at ht
  unfold charge
  rw [weighted_harmonic_succ k, ht]
  ring

/-- A single birth or death changes the correction by at most one. -/
lemma charge_diff {m k : ℕ} (hm : 131072 ≤ m) (hk : k < m) :
    |charge m (k+1) - charge m k| ≤ 1 := by
  rw [charge_succ hk, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 9600 / m)]
  have pos (s : ℕ) : 0 ≤ (harmonic s : ℝ) := by simpa using hmono (Nat.zero_le s)
  have hb : |(harmonic (m-(k+1)) : ℝ) - harmonic k| ≤ harmonic m :=
    abs_sub_le_iff.mpr
      ⟨(sub_le_self _ (pos k)).trans (hmono (Nat.sub_le _ _)),
        (sub_le_self _ (pos _)).trans (hmono hk.le)⟩
  refine (mul_le_mul_of_nonneg_left hb (by positivity : (0:ℝ) ≤ 9600 / m)).trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ (by exact_mod_cast (show 0 < m by omega)), one_mul]
  exact harmonic_estimate hm

/-- The unnormalized within-clique drift of the negative correction is
constant on all mixed counts. -/
lemma charge_curvature {m k : ℕ} (hp : 0 < k) (hk : k < m) :
    (k : ℝ) * ((m : ℝ) - k) *
      ((charge m k - charge m (k+1)) + (charge m k - charge m (k-1))) = 9600 := by
  have hu := charge_succ (show k-1 < m by omega)
  rw [Nat.sub_add_cancel hp] at hu
  have hd := charge_succ hk
  have h1 := harmonic_succ (k-1)
  rw [Nat.sub_add_cancel hp] at h1
  have h2 := harmonic_succ (m-(k+1))
  rw [show m-(k+1)+1=m-k by omega] at h2
  rw [h1, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast] at hd
  rw [h2, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, Nat.cast_sub hk.le] at hu
  rw [← neg_sub (charge m (k+1)), hd, hu]
  have hk' : (k : ℝ) < m := by exact_mod_cast hk
  have hm : 0 < m := by omega
  have ht : (0:ℝ) < (m:ℝ) - k := sub_pos.mpr hk'
  field_simp
  ring

end Invasion
end

end

/-! ## The corrected score and its one-step increments -/

section

noncomputable section
namespace Invasion
open scoped Classical
variable {R : Type} [Fintype R] {n : ℕ}

/-- The score interpolates among the 16 pure configurations. Subtracting the
clique corrections gives positive local drift in every mixed group. -/
def potential (l : Label R n) (S : State n) : ℝ :=
  width R * score (frac l S) - ∑ i, charge (width R) (count l S i)

@[simp] lemma potential_empty (l : Label R n) : potential l ∅ = 0 := by
  simp [potential]

@[simp] lemma potential_full (l : Label R n) :
    potential l Finset.univ = (width R : ℝ) * 584 := by simp [potential]

lemma potential_diff (l : Label R n) (S T : State n) (i : GroupId)
    (he : ∀ j, j ≠ i → count l T j = count l S j) :
    potential l T - potential l S =
      ((count l T i : ℝ) - count l S i) * slope (frac l S) i +
        (charge (width R) (count l S i) - charge (width R) (count l T i)) := by
  have hc : (∑ j, charge (width R) (count l S j)) -
      (∑ j, charge (width R) (count l T j)) =
      charge (width R) (count l S i) - charge (width R) (count l T i) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · intro j _ hne
      rw [he j hne, sub_self]
    · simp
  have hf := score_diff (frac l S) (frac l T) i (by
    intro j hj
    simp only [frac, he j hj])
  have hm : (width R : ℝ) ≠ 0 := by exact_mod_cast (width_pos R).ne'
  have ht : (width R : ℝ) * (score (frac l T) - score (frac l S)) =
      ((count l T i : ℝ) - count l S i) * slope (frac l S) i := by
    rw [hf]
    change (width R : ℝ) * (((count l T i : ℝ) / width R -
      (count l S i : ℝ) / width R) * _) = _
    field_simp
  unfold potential
  linarith only [hc, ht]

def rise (l : Label R n) (S : State n) (i : GroupId) : ℝ :=
  slope (frac l S) i +
    (charge (width R) (count l S i) - charge (width R) (count l S i + 1))

def fall (l : Label R n) (S : State n) (i : GroupId) : ℝ :=
  -slope (frac l S) i +
    (charge (width R) (count l S i) - charge (width R) (count l S i - 1))

def inc (l : Label R n) (S : State n) (x y : Point R) : ℝ :=
  potential l (move S (l x) (l y)) - potential l S

lemma potential_insert {l : Label R n} {S : State n} {i : GroupId} {t : Slot R}
    (ht : l (i,t) ∉ S) :
    potential l (insert (l (i,t)) S) - potential l S = rise l S i := by
  rw [potential_diff l _ _ i (fun _ hj ↦ count_insert_other l S t hj), count_insert ht, rise]
  push_cast
  ring

lemma potential_erase {l : Label R n} {S : State n} {i : GroupId} {t : Slot R}
    (ht : l (i,t) ∈ S) :
    potential l (S.erase (l (i,t))) - potential l S = fall l S i := by
  rw [potential_diff l _ _ i (fun _ hj ↦ count_erase_other l S t hj), count_erase ht, fall,
    Nat.cast_sub (count_pos ht), Nat.cast_one]
  ring

lemma inc_eq (l : Label R n) (S : State n) (x y : Point R) :
    inc l S x y = if l x ∈ S then
        (if l y ∈ S then 0 else rise l S y.1)
      else (if l y ∈ S then fall l S y.1 else 0) := by
  rcases y with ⟨i,t⟩
  unfold inc move
  by_cases hx : l x ∈ S <;> by_cases hy : l (i,t) ∈ S
  · simp [hx, hy]
  · simpa only [ite_eq_left hx, ite_eq_right hy] using potential_insert hy
  · simpa only [ite_eq_right hx, ite_eq_left hy] using potential_erase hy
  · simp [hx, hy]

@[simp] lemma inc_self (l : Label R n) (S : State n) (x : Point R) : inc l S x x = 0 := by
  rw [inc_eq]
  split <;> simp_all

lemma rise_interval (hm : 131072 ≤ width R) (l : Label R n) (S : State n)
    (i : GroupId) (hk : count l S i < width R) :
    slope (frac l S) i - 1 ≤ rise l S i ∧ rise l S i ≤ slope (frac l S) i + 1 := by
  unfold rise
  constructor <;> linarith only [abs_le.mp (charge_diff hm hk)]

lemma fall_interval (hm : 131072 ≤ width R) (l : Label R n) (S : State n)
    (i : GroupId) (hk : 0 < count l S i) :
    -slope (frac l S) i - 1 ≤ fall l S i ∧ fall l S i ≤ -slope (frac l S) i + 1 := by
  have he := charge_diff hm (show count l S i - 1 < width R from
    (Nat.sub_lt hk Nat.one_pos).trans_le (count_le l S i))
  rw [Nat.sub_add_cancel hk] at he
  unfold fall
  constructor <;> linarith only [abs_le.mp he]

lemma inc_bound (hm : 131072 ≤ width R) (l : Label R n) (S : State n) (x y : Point R) :
    if l x ∈ S then 0 ≤ inc l S x y ∧ inc l S x y ≤ 300
    else -300 ≤ inc l S x y ∧ inc l S x y ≤ 0 := by
  rcases y with ⟨i,t⟩
  rw [inc_eq]
  have hd := slope_bound (frac_range l S) i
  by_cases hx : l x ∈ S <;> by_cases hy : l (i,t) ∈ S
  · norm_num [hx, hy]
  · simp only [ite_eq_left hx, ite_eq_right hy]
    constructor <;> linarith only [hd, rise_interval hm l S i (count_lt hy)]
  · simp only [ite_eq_right hx, ite_eq_left hy]
    constructor <;> linarith only [hd, fall_interval hm l S i (count_pos hy)]
  · norm_num [hx, hy]

end Invasion
end

end

/-! ## Splitting the exact drift into clique and bridge terms -/

section

noncomputable section
namespace Invasion
open scoped Classical
variable {R : Type} [Fintype R] {n : ℕ}

def center (l : Label R n) (S : State n) (x : Point R) : GroupId :=
  if l x ∈ S then 0 else 1

/-- Contribution from the unmodified clique in one group. -/
def localDrift (l : Label R n) (S : State n) (i : GroupId) : ℝ :=
  ∑ s : Slot R, ∑ t : Slot R, inc l S (i,s) (i,t)

/-- Difference between a bridge contribution and the local replacement
which it displaces. Inactive slots contribute zero. -/
def adjustment (l : Label R n) (S : State n) (i j : GroupId) (b : Bool) : ℝ :=
  if link (center l S (i,port j b)) i j then
    inc l S (i,port j b) (j,port i b) - inc l S (i,port j b) (i,port j (!b))
  else 0

lemma row_eq (l : Label R n) (S : State n) (x : Point R) :
    ∑ w ∈ nbr (if l x ∈ S then network l 0 else network l 1) (l x),
      (potential l (move S (l x) w) - potential l S) =
    ∑ t : Slot R, inc l S x (target (center l S x) x t) := by
  have he : (if l x ∈ S then network l 0 else network l 1) = network l (center l S x) := by
    unfold center
    split <;> rfl
  rw [he]
  exact network_row l _ x (fun w ↦ potential l (move S (l x) w) - potential l S)
    (inc_self l S x)

lemma port_row (l : Label R n) (S : State n) (i j : GroupId) (b : Bool) :
    (∑ t : Slot R, inc l S (i,port j b)
        (target (center l S (i,port j b)) (i,port j b) t)) =
      (∑ t : Slot R, inc l S (i,port j b) (i,t)) + adjustment l S i j b := by
  have h (t : Slot R) : inc l S (i,port j b)
      (target (center l S (i,port j b)) (i,port j b) t) =
      inc l S (i,port j b) (i,t) + if t = port j (!b) then adjustment l S i j b else 0 := by
    by_cases he : t = port j (!b)
    · subst t
      by_cases ha : link (center l S (i,port j b)) i j
      · simp only [target_bridge ha, adjustment, ite_eq_left ha, ↓reduceIte]
        ring
      · simp [target_port, ha, adjustment]
    · simp [target_port, he]
  simp_rw [h]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]

/-- Split the exact Moran drift into local terms and the 32 port adjustments. -/
theorem drift_eq (l : Label R n) (S : State n) :
    drift (network l 0) (network l 1) (potential l) S =
      (∑ i, localDrift l S i) + ∑ i, ∑ j, ∑ b, adjustment l S i j b := by
  rw [drift, ← Equiv.sum_comp l, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [row_eq, localDrift]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type (f := fun s : Slot R ↦
    ∑ t : Slot R, inc l S (i,s) (i,t)), Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [← show ∀ j b, (port j b : Slot R) = Sum.inl (j,b) from fun _ _ ↦ rfl,
    port_row, target_ordinary, Finset.sum_add_distrib]
  ring

lemma adjustment_lower (hm : 131072 ≤ width R) (l : Label R n) (S : State n)
    (i j : GroupId) (b : Bool) : -300 ≤ adjustment l S i j b := by
  unfold adjustment
  split
  · have h1 := inc_bound hm l S (i,port j b) (j,port i b)
    have h2 := inc_bound hm l S (i,port j b) (i,port j (!b))
    split at h1 <;> rename_i h
    · rw [ite_eq_left h] at h2
      linarith only [h1, h2]
    · rw [ite_eq_right h] at h2
      linarith only [h1, h2]
  · norm_num

end Invasion
end

end

/-! ## At least one group contains both types -/

section

noncomputable section
namespace Invasion
open scoped Classical
variable {R : Type} [Fintype R] {n : ℕ}

/-- In a clique with k mutants there are k(m-k) directed edges of each
kind across the cut. -/
lemma local_eq (l : Label R n) (S : State n) (i : GroupId) :
    localDrift l S i = (count l S i : ℝ) * ((width R : ℝ) - count l S i) *
      (rise l S i + fall l S i) := by
  let M := members l S i
  have hc : (Mᶜ.card : ℝ) = (width R : ℝ) - count l S i := by
    rw [Finset.card_compl, Nat.cast_sub M.card_le_univ]
    rfl
  have hm (s : Slot R) (hs : s ∈ M) : l (i,s) ∈ S :=
    (mem_members _ _ _ _).mp hs
  have hr (s : Slot R) (hs : s ∈ Mᶜ) : l (i,s) ∉ S :=
    fun h ↦ Finset.mem_compl.mp hs ((mem_members _ _ _ _).mpr h)
  have hmrow (s : Slot R) (hs : s ∈ M) :
      (∑ t : Slot R, inc l S (i,s) (i,t)) = (Mᶜ.card : ℝ) * rise l S i := by
    rw [← Finset.sum_add_sum_compl M]
    have h₁ : ∑ t ∈ M, inc l S (i,s) (i,t) = 0 := by
      exact Finset.sum_eq_zero fun t ht ↦ by
        rw [inc_eq, ite_eq_left (hm s hs), ite_eq_left (hm t ht)]
    rw [h₁, zero_add, Finset.sum_congr rfl (g := fun _ ↦ rise l S i) (fun t ht ↦ by
      rw [inc_eq, ite_eq_left (hm s hs), ite_eq_right (hr t ht)]), Finset.sum_const,
      nsmul_eq_mul]
  have hrrow (s : Slot R) (hs : s ∈ Mᶜ) :
      (∑ t : Slot R, inc l S (i,s) (i,t)) = (M.card : ℝ) * fall l S i := by
    rw [← Finset.sum_add_sum_compl M]
    have h₁ : ∑ t ∈ Mᶜ, inc l S (i,s) (i,t) = 0 := by
      exact Finset.sum_eq_zero fun t ht ↦ by
        rw [inc_eq, ite_eq_right (hr s hs), ite_eq_right (hr t ht)]
    rw [h₁, add_zero, Finset.sum_congr rfl (g := fun _ ↦ fall l S i) (fun t ht ↦ by
      rw [inc_eq, ite_eq_right (hr s hs), ite_eq_left (hm t ht)]), Finset.sum_const,
      nsmul_eq_mul]
  rw [localDrift, ← Finset.sum_add_sum_compl M, Finset.sum_congr rfl hmrow,
    Finset.sum_congr rfl hrrow, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
    hc, show M.card = count l S i from rfl]
  ring

/-- Each mixed group contributes the same amount regardless of its composition. -/
lemma mixed_local {l : Label R n} {S : State n} {i : GroupId} (hp : 0 < count l S i)
    (hk : count l S i < width R) : localDrift l S i = 9600 := by
  rw [local_eq, rise, fall]
  linarith only [charge_curvature hp hk]

lemma local_nonneg (l : Label R n) (S : State n) (i : GroupId) : 0 ≤ localDrift l S i := by
  rcases (count_le l S i).eq_or_lt with he|hk
  · rw [local_eq, he, sub_self, mul_zero, zero_mul]
  rcases (Nat.zero_le (count l S i)).eq_or_lt with he|hp
  · rw [local_eq, ← he, Nat.cast_zero, zero_mul, zero_mul]
  rw [mixed_local hp hk]
  norm_num

/-- It suffices to have one mixed group. All 32 reserved ports together
can cost at most its contribution. -/
theorem mixed_drift (hm : 131072 ≤ width R) {l : Label R n} {S : State n} {i : GroupId}
    (hp : 0 < count l S i) (hk : count l S i < width R) :
    0 ≤ drift (network l 0) (network l 1) (potential l) S := by
  have h1 : 9600 ≤ ∑ j, localDrift l S j := by
    rw [← mixed_local hp hk]
    exact Finset.single_le_sum (fun j _ ↦ local_nonneg l S j) (Finset.mem_univ i)
  have h2 : (∑ _i : GroupId, ∑ _j : GroupId, ∑ _b : Bool, (-300:ℝ)) ≤
      ∑ i, ∑ j, ∑ b, adjustment l S i j b :=
    Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
      Finset.sum_le_sum fun c _ ↦ adjustment_lower hm l S a b c
  have he : (∑ _i : GroupId, ∑ _j : GroupId, ∑ _b : Bool, (-300:ℝ)) = -9600 :=
    by norm_num [GroupId]
  rw [he] at h2
  rw [drift_eq]
  linarith only [h1,h2]

end Invasion
end

end

/-! ## The other configurations and global subharmonicity -/

section

noncomputable section
namespace Invasion
open scoped Classical
variable {R : Type} [Fintype R] {n : ℕ}
variable {l : Label R n} {S : State n} {s : GroupId → Bool}

/-- One bit specifies the common type of all sites in a group. -/
def homogeneous (l : Label R n) (S : State n) (s : GroupId → Bool) : Prop :=
  ∀ i t, l (i,t) ∈ S ↔ s i = true

lemma corner_frac (hs : homogeneous l S s) : frac l S = corner s := by
  funext i
  by_cases he : s i = true
  · have hf : members l S i = Finset.univ := by
      ext t
      simp [hs i t, he]
    have hc : count l S i = width R := by rw [count, hf, Finset.card_univ]
    rw [frac, hc, div_self (by exact_mod_cast (width_pos R).ne'), corner, ite_eq_left he]
  · have hf : members l S i = ∅ := by
      ext t
      simp [hs i t, he]
    simp [frac, count, hf, corner, he]

private lemma pure_adjustment (hm : 131072 ≤ width R) (hs : homogeneous l S s)
    (i j : GroupId) (b : Bool) : credit s i j ≤ adjustment l S i j b := by
  have h₀ : inc l S (i,port j b) (i,port j (!b)) = 0 := by
    rw [inc_eq]
    simp only [hs _ _]
    split <;> rfl
  have hc : center l S (i,port j b) = if s i then 0 else 1 := by
    simp only [center, hs _ _]
  rw [credit, adjustment, hc, h₀, sub_zero]
  by_cases hl : link (if s i then 0 else 1) i j
  · simp only [ite_eq_left hl]
    rw [inc_eq]
    simp only [hs _ _]
    by_cases h₁ : s i = true <;> by_cases h₂ : s j = true
    · simp [h₁, h₂]
    · have hk := count_lt (l := l) (i := j) (t := port i b) (S := S)
        (fun he ↦ h₂ ((hs _ _).mp he))
      simpa only [ite_eq_left h₁, ite_eq_right h₂, corner_frac hs] using
        (rise_interval hm l S j hk).1
    · have hp := count_pos ((hs j (port i b)).mpr h₂)
      simpa only [ite_eq_right h₁, ite_eq_left h₂, corner_frac hs] using
        (fall_interval hm l S j hp).1
    · simp [h₁, h₂]
  · simp only [ite_eq_right hl, le_refl]

lemma pure_drift (hm : 131072 ≤ width R) (hs : homogeneous l S s) :
    0 ≤ drift (network l 0) (network l 1) (potential l) S := by
  rw [drift_eq]
  refine add_nonneg (Finset.sum_nonneg (fun _ _ ↦ local_nonneg _ _ _)) ?_
  have hc : (0:ℝ) ≤ ∑ i, ∑ j, ∑ _b : Bool, credit s i j := by
    simp only [Fintype.sum_bool, Finset.sum_add_distrib]
    exact add_nonneg (credit_nonneg s) (credit_nonneg s)
  exact hc.trans (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
    Finset.sum_le_sum fun b _ ↦ pure_adjustment hm hs i j b)

/-- The same potential works on the whole microscopic state space. -/
theorem potential_subharmonic (hm : 131072 ≤ width R) (l : Label R n) (S : State n) :
    0 ≤ drift (network l 0) (network l 1) (potential l) S := by
  by_cases h : ∃ i, 0 < count l S i ∧ count l S i < width R
  · obtain ⟨i, hp, hk⟩ := h
    exact mixed_drift hm hp hk
  let s : GroupId → Bool := fun i ↦ decide (count l S i = width R)
  apply pure_drift (s := s) hm
  intro i t
  simp only [s, decide_eq_true_eq]
  constructor
  · intro ht
    exact (count_le l S i).eq_or_lt.resolve_right fun hk ↦ h ⟨i, count_pos ht, hk⟩
  · intro he
    by_contra ht
    exact (count_lt ht).ne he

end Invasion
end

end

/-! ## The uniform singleton bound in both directions -/

section

noncomputable section
namespace Invasion
open scoped Classical ENNReal
variable {R : Type} [Fintype R] {n : ℕ}

/-- At most one unit of the singleton slope is needed for the charge. -/
lemma singleton_lower (hm : 131072 ≤ width R) (l : Label R n) (i : GroupId) (t : Slot R) :
    slope (fun _ ↦ 0) i - 1 ≤ potential l {l (i,t)} := by
  have h := (rise_interval hm l ∅ i (by rw [count_empty]; exact width_pos R)).1
  have he := potential_insert (l := l) (S := ∅) (i := i) (t := t) (Finset.notMem_empty _)
  rw [← he, potential_empty, sub_zero, frac_empty] at h
  exact h

lemma sum_potential (hm : 131072 ≤ width R) (l : Label R n) :
    (width R : ℝ) * 585 ≤ ∑ v : Fin n, potential l {v} := by
  rw [← Equiv.sum_comp l, Fintype.sum_prod_type]
  calc
    _ = ∑ i : GroupId, ∑ _t : Slot R, (slope (fun _ ↦ 0) i - 1) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
        Finset.sum_sub_distrib, slope_sum]
      norm_num [GroupId, width]
    _ ≤ _ := Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun t _ ↦ singleton_lower hm l i t

/-- Quantitative fixation bound, first in the specified direction. -/
theorem invasion_lower [Nonempty R] (hm : 131072 ≤ width R) (hn : 2 ≤ n) (l : Label R n) :
    (585 / 584 : ℝ≥0∞) / n ≤
      MoranProcess.uniformFixationProbability (network l 1) (network l 0) 1 := by
  have h : (width R : ℝ) * 585 ≤ ∑ v : Fin n,
      potential l Finset.univ * fix (network l 0) (network l 1) {v} :=
    (sum_potential hm l).trans (Finset.sum_le_sum fun v _ ↦
      comparison hn (network_connected l 0) (network_connected l 1)
        (network_regular l 0) (network_regular l 1) (potential l)
        (potential_subharmonic hm l) (potential_empty l) {v})
  rw [← Finset.mul_sum, potential_full, mul_assoc] at h
  have hp : (0 : ℝ) < width R := by exact_mod_cast width_pos R
  have ht := le_of_mul_le_mul_left h hp
  apply uniform_lower
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 584), mul_comm]
  exact ht

/-- Swapping the centers proves the same bound for invasion in reverse. -/
theorem reverse_lower [Nonempty R] (hm : 131072 ≤ width R) (hn : 2 ≤ n) (l : Label R n) :
    (585 / 584 : ℝ≥0∞) / n ≤
      MoranProcess.uniformFixationProbability (network l 0) (network l 1) 1 := by
  have h := invasion_lower hm hn ((renamePoint (Equiv.swap 0 1)).trans l)
  rw [network_relabel, network_relabel, Equiv.swap_apply_right, Equiv.swap_apply_left] at h
  exact h

end Invasion
end

end

/-! ## An isomorphic pair for every large group size and the exact PR theorem -/

section

namespace MutualInvasion

open scoped ENNReal
open Invasion

private lemma centers_iso {R : Type} {n : ℕ} (l : Label R n) :
    Nonempty (SimpleGraph.Iso (network l 0) (network l 1)) := by
  let p := Equiv.swap (0 : GroupId) 1
  let l' : Label R n := (renamePoint p).trans l
  have he : network l' 0 = network l 1 := by
    rw [show l' = (renamePoint p).trans l from rfl, network_relabel]
    exact congrArg (network l) (Equiv.swap_apply_left _ _)
  rw [← he]
  refine ⟨⟨l.symm.trans l', ?_⟩⟩
  intro u v
  obtain ⟨x,rfl⟩ := l.surjective u
  obtain ⟨y,rfl⟩ := l.surjective v
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply, network_adj]

open scoped Classical in
/-- For every sufficiently large group size the two graphs can even have the
same degree and be isomorphic. Each direction beats neutrality by a factor of
at least 585/584. -/
theorem mutualInvasion_family (m : ℕ) (hm : 131072 ≤ m) :
    ∃ G H : SimpleGraph (Fin (4*m)),
      G.Connected ∧ H.Connected ∧ G.IsRegularOfDegree (m-1) ∧ H.IsRegularOfDegree (m-1) ∧
      Nonempty (SimpleGraph.Iso G H) ∧
      (585 / 584 : ℝ≥0∞) / ((4*m : ℕ) : ℝ≥0∞) ≤ MoranProcess.uniformFixationProbability H G 1 ∧
      (585 / 584 : ℝ≥0∞) / ((4*m : ℕ) : ℝ≥0∞) ≤ MoranProcess.uniformFixationProbability G H 1 := by
  let R := Fin (m-8)
  have hR : Nonempty R := ⟨⟨0, by show 0 < m-8; omega⟩⟩
  have hw : width R = m := by
    simp only [width, Slot, GroupId, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool,
      R, Fintype.card_fin]
    omega
  have he : Fintype.card (Point R) = Fintype.card (Fin (4*m)) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    change 4 * width R = 4 * m
    rw [hw]
  let l : Label R (4*m) := Fintype.equivOfCardEq he
  have hsize : 131072 ≤ width R := hw.symm ▸ hm
  have hn : 2 ≤ 4*m := by omega
  refine ⟨network l 0, network l 1, network_connected l 0, network_connected l 1, ?_, ?_,
    centers_iso l, invasion_lower hsize hn l, reverse_lower hsize hn l⟩
  · have h := network_regular l 0
    change (network l 0).IsRegularOfDegree (width R-1) at h
    rwa [hw] at h
  · have h := network_regular l 1
    change (network l 1).IsRegularOfDegree (width R-1) at h
    rwa [hw] at h

private lemma benchmark_lt {n : ℕ} (hn : 0 < n) :
    1 / (n : ℝ≥0∞) < (585 / 584 : ℝ≥0∞) / n := by
  refine ENNReal.div_lt_div_right (by exact_mod_cast hn.ne') (by finiteness) ?_
  rw [← ENNReal.toReal_lt_toReal ENNReal.one_ne_top (by finiteness), ENNReal.toReal_div]
  norm_num

open scoped Classical in
/-- Do there exist two connected regular graphs $G,H$ on the same $n$ vertices such that both
$\rho(G,H)>1/n$ and $\rho(H,G)>1/n$? The graphs may have different regular degrees. -/
theorem exists_mutualInvasion :
    ∃ (n d e : ℕ) (G H : SimpleGraph (Fin n)), 2 ≤ n ∧
      G.Connected ∧ H.Connected ∧ G.IsRegularOfDegree d ∧ H.IsRegularOfDegree e ∧
      1 / (n : ℝ≥0∞) < MoranProcess.uniformFixationProbability H G 1 ∧
      1 / (n : ℝ≥0∞) < MoranProcess.uniformFixationProbability G H 1 := by
  obtain ⟨G,H,hG,hH,dG,dH,_,u,v⟩ := mutualInvasion_family 131072 le_rfl
  refine ⟨4*131072, 131072-1, 131072-1, G, H, by decide, hG, hH, dG, dH, ?_, ?_⟩
  · exact (benchmark_lt (n := 4*131072) (by decide)).trans_le u
  · exact (benchmark_lt (n := 4*131072) (by decide)).trans_le v

end MutualInvasion

#print axioms MutualInvasion.mutualInvasion_family
#print axioms MutualInvasion.exists_mutualInvasion

end
