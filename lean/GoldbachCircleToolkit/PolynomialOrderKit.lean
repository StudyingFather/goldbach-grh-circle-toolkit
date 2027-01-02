/-
Copyright (c) 2027 StudyingFather

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Adapted from StudyingFather's proof in CGandGameEngineLearner/goldbach-proofs,
commit 08303ed54373c5dc623cea1d2089fbdca1f6413c. The original source has no
separate copyright notice.
-/
import Mathlib

/-!
# Polynomial values at inverse powers in a valued field

Suppose an additive order on nonzero elements takes rational values and
reverses the valuation comparison. Fix a nonzero element π of order one.
Evaluating a nonzero polynomial at π^(-m) eventually gives an order
with slope equal to the negative of its degree.

For a finite family of polynomials with constant terms one, a uniform
lower bound on the sum of orders for arbitrarily large m forces every
polynomial to be one. The order assigned to zero is immaterial.
-/

namespace GoldbachCircleToolkit.PolynomialOrder

open Filter Topology Finset

variable {E Γ : Type*} [Field E] [LinearOrderedCommGroupWithZero Γ] [Valued E Γ]

/-- Additive order of a power of a nonzero element. -/
lemma order_pow (ord : E → ℚ)
    (ho : ∀ x y, x ≠ 0 → y ≠ 0 → ord (x*y) = ord x + ord y)
    (x : E) (hx : x ≠ 0) (n : ℕ) : ord (x^n) = (n:ℚ) * ord x := by
  induction n with
  | zero =>
    have h := ho 1 1 one_ne_zero one_ne_zero
    rw [one_mul] at h
    simp only [pow_zero,Nat.cast_zero,zero_mul]
    linarith
  | succ n ih => rw [pow_succ,ho _ _ (pow_ne_zero _ hx) hx,ih,Nat.cast_succ,add_mul,one_mul]

/-- Powers of an element of positive order converge to zero. -/
lemma order_decay (ord : E → ℚ)
    (ho : ∀ x y, x ≠ 0 → y ≠ 0 → ord (x*y) = ord x + ord y)
    (he : ∀ x y, x ≠ 0 → y ≠ 0 → (Valued.v x ≤ Valued.v y ↔ ord y ≤ ord x))
    (x : E) (hp : 0 < ord x) (hx : x ≠ 0) :
    Tendsto (fun m : ℕ => x^m) atTop (𝓝 0) := by
  intro s hs
  obtain ⟨γ,hγ⟩ := Valued.mem_nhds_zero.mp hs
  obtain ⟨z,hz⟩ : ∃ z : E, Valued.v.restrict z = γ.val :=
    MonoidWithZeroHom.ValueGroup₀.restrict₀_surjective
      (Valued.v (R:=E)).toMonoidWithZeroHom γ.val
  have zn : z ≠ 0 := by
    intro z0
    rw [z0,map_zero] at hz
    exact γ.ne_zero hz.symm
  obtain ⟨N,hN⟩ := exists_nat_gt (ord z / ord x)
  rw [Filter.mem_map]
  refine Filter.mem_of_superset (eventually_ge_atTop N) ?_
  intro n hn
  apply hγ
  change Valued.v.restrict (x^n) < γ.val
  rw [← hz,Valuation.restrict_lt_iff,← not_le,he _ _ zn (pow_ne_zero _ hx),not_le,
    order_pow ord ho x hx]
  exact (div_lt_iff₀ hp).mp (hN.trans_le (Nat.cast_le.mpr hn))

open Polynomial hiding map_ne_zero

omit [Valued E Γ] in
/-- Express evaluation at inverse powers using the reverse polynomial. -/
lemma reverse_at_inv_pow (π : E) (hp : π ≠ 0) (q : Polynomial E) (m : ℕ) :
    q.eval (π⁻¹ ^ m) = q.reverse.eval (π^m) * (π⁻¹ ^ m) ^ q.natDegree := by
  let : Invertible (π⁻¹ ^ m) := invertibleOfNonzero (pow_ne_zero _ (inv_ne_zero hp))
  have h := Polynomial.eval₂_reverse_mul_pow (RingHom.id E) (π⁻¹ ^ m) q
  simpa [invOf_eq_inv,inv_pow] using h.symm

variable (ord : E → ℚ)
    (ho : ∀ x y, x ≠ 0 → y ≠ 0 → ord (x*y) = ord x + ord y)
    (he : ∀ x y, x ≠ 0 → y ≠ 0 → (Valued.v x ≤ Valued.v y ↔ ord y ≤ ord x))
    (π : E) (hp : π ≠ 0) (hπ : ord π = 1)

include ho he hp hπ in
/-- The leading term determines the eventual order along inverse powers. -/
theorem eventual_polynomial_order (q : Polynomial E) (hq : q ≠ 0) :
    ∀ᶠ m : ℕ in atTop, q.eval (π⁻¹ ^ m) ≠ 0 ∧
      ord (q.eval (π⁻¹ ^ m)) = ord q.leadingCoeff - (q.natDegree:ℚ) * m := by
  have hl : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq
  have dec := order_decay ord ho he π (by rw [hπ]; exact one_pos) hp
  have ev : Tendsto (fun m : ℕ => q.reverse.eval (π^m)) atTop (𝓝 q.leadingCoeff) := by
    have ht := q.reverse.continuous.continuousAt (x:=0) |>.tendsto.comp dec
    simpa [Function.comp_def,← Polynomial.coeff_zero_eq_eval_zero,coeff_zero_reverse] using ht
  have val : ∀ᶠ m : ℕ in atTop,
      Valued.v.restrict (q.reverse.eval (π^m)) = Valued.v.restrict q.leadingCoeff :=
    ev.eventually ((Valued.isOpen_sphere E ((map_ne_zero _).mpr hl)).eventually_mem rfl)
  have oi : ord π⁻¹ = -1 := by
    have hm := ho π π⁻¹ hp (inv_ne_zero hp)
    have h1 := order_pow ord ho π hp 0
    rw [mul_inv_cancel₀ hp,hπ] at hm
    simp only [pow_zero,Nat.cast_zero,zero_mul] at h1
    linarith
  filter_upwards [val] with m hm
  have e := Valued.v.restrict_inj.mp hm
  have hn : q.reverse.eval (π^m) ≠ 0 := by
    intro h
    rw [h,map_zero] at e
    exact ((map_ne_zero (Valued.v (R:=E))).mpr hl) e.symm
  have heq : ord (q.reverse.eval (π^m)) = ord q.leadingCoeff :=
    le_antisymm ((he _ _ hl hn).mp e.symm.le) ((he _ _ hn hl).mp e.le)
  have hn' : π⁻¹ ^ m ≠ 0 := pow_ne_zero _ (inv_ne_zero hp)
  rw [reverse_at_inv_pow π hp]
  refine ⟨mul_ne_zero hn (pow_ne_zero _ hn'),?_⟩
  rw [ho _ _ hn (pow_ne_zero _ hn'),heq,order_pow ord ho _ hn',
    order_pow ord ho _ (inv_ne_zero hp),oi]
  ring

include ho he hp hπ in
/-- A lower bound attained arbitrarily far out suffices for rigidity. -/
theorem unit_polynomials {ι : Type*} (s : Finset ι) (P : ι → Polynomial E)
    (hzero : ∀ i ∈ s, (P i).eval 0 = 1)
    (lower : ℚ) (h : ∃ᶠ m : ℕ in atTop,
      lower ≤ ∑ i ∈ s, ord ((P i).eval (π⁻¹ ^ m))) :
    ∀ i ∈ s, P i = 1 := by
  have vals : ∀ᶠ m : ℕ in atTop, ∀ i ∈ s,
      ord ((P i).eval (π⁻¹ ^ m)) =
        ord (P i).leadingCoeff - ((P i).natDegree:ℚ) * m := by
    apply (eventually_all_finset s).mpr
    intro i hi
    have ne : P i ≠ 0 := by
      intro e
      have := hzero i hi
      rw [e,eval_zero] at this
      exact zero_ne_one this
    exact (eventual_polynomial_order ord ho he π hp hπ _ ne).mono (fun _ h => h.2)
  let A := ∑ i ∈ s, ord (P i).leadingCoeff
  let D := ∑ i ∈ s, ((P i).natDegree : ℚ)
  have hD : D ≤ 0 := by
    by_contra! hd
    obtain ⟨N,hN⟩ := exists_nat_gt ((A - lower) / D)
    obtain ⟨m,hm,hv,hmN⟩ := (h.and_eventually (vals.and (eventually_ge_atTop N))).exists
    have hlt := (div_lt_iff₀ hd).mp (hN.trans_le (Nat.cast_le.mpr hmN))
    have eq : (∑ i ∈ s, ord ((P i).eval (π⁻¹ ^ m))) = A - D * m := by
      unfold A D
      rw [sum_mul,← sum_sub_distrib]
      exact sum_congr rfl hv
    linarith
  have sum0 : D = 0 :=
    le_antisymm hD (sum_nonneg fun i _ => Nat.cast_nonneg _)
  intro i hi
  have deg : (P i).natDegree = 0 := by
    exact_mod_cast (sum_eq_zero_iff_of_nonneg (fun j hj => Nat.cast_nonneg _)).mp sum0 i hi
  rw [eq_C_of_natDegree_eq_zero deg,coeff_zero_eq_eval_zero,hzero i hi,map_one]

end GoldbachCircleToolkit.PolynomialOrder
