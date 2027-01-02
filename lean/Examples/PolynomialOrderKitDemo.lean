/- Copyright (c) 2027 StudyingFather. Released under Apache-2.0. -/
import GoldbachCircleToolkit.PolynomialOrderKit

open Filter Topology GoldbachCircleToolkit.PolynomialOrder

namespace GoldbachCircleToolkit.PolynomialOrderKitDemo

/-- If the order sums for two normalized polynomials eventually vanish,
both polynomials are constant. -/
theorem pair_of_zero_sum {E Γ : Type*} [Field E] [LinearOrderedCommGroupWithZero Γ]
    [Valued E Γ] (ord : E → ℚ)
    (ho : ∀ x y, x ≠ 0 → y ≠ 0 → ord (x*y) = ord x + ord y)
    (he : ∀ x y, x ≠ 0 → y ≠ 0 → (Valued.v x ≤ Valued.v y ↔ ord y ≤ ord x))
    (π : E) (hp : π ≠ 0) (hπ : ord π = 1)
    (P Q : Polynomial E) (hP : P.eval 0 = 1) (hQ : Q.eval 0 = 1)
    (hs : ∀ᶠ m : ℕ in atTop, ord (P.eval (π⁻¹ ^ m)) + ord (Q.eval (π⁻¹ ^ m)) = 0) :
    P = 1 ∧ Q = 1 := by
  let f : Bool → Polynomial E := fun i => if i then P else Q
  have h : ∀ i ∈ Finset.univ, f i = 1 := by
    apply unit_polynomials ord ho he π hp hπ Finset.univ f _ 0
    · apply Filter.Eventually.frequently
      filter_upwards [hs] with m hm
      simpa [f,Fintype.sum_bool,add_comm] using hm.ge
    · intro i _
      cases i <;> simp [f,hP,hQ]
  exact ⟨h true (Finset.mem_univ _),h false (Finset.mem_univ _)⟩

end GoldbachCircleToolkit.PolynomialOrderKitDemo
