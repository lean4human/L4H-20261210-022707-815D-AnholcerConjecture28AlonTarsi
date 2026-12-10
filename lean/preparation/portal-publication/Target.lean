import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

open MvPolynomial

def AnholcerConjecture28.edgeCount {n m : ℕ} (H : Fin m → Finset (Fin n)) (S : Finset (Fin n)) : ℕ :=
  (Finset.univ.filter fun e => H e ⊆ S).card

/-- The source's maximum over nonempty vertex subsets, counting edge multiplicities. -/
noncomputable def AnholcerConjecture28.density {n m : ℕ} [NeZero n] (H : Fin m → Finset (Fin n)) : ℚ :=
  (Finset.univ.filter fun S : Finset (Fin n) => S.Nonempty).sup'
    (by refine ⟨Finset.univ, ?_⟩; simp) (fun S : Finset (Fin n) =>
    (AnholcerConjecture28.edgeCount H S : ℚ) / (S.card : ℚ))

/-- The bound AT(p) ≤ k using exactly the source's maximum-total-degree convention. -/
def AnholcerConjecture28.ATAtMost {K : Type*} [CommSemiring K] {n : ℕ} (p : MvPolynomial (Fin n) K) (k : ℕ) : Prop :=
  ∃ d : Fin n →₀ ℕ, p.coeff d ≠ 0 ∧ (d.sum fun _ e => e) = p.totalDegree ∧ ∀ i, d i < k

/-- Each index is an edge occurrence, so equal vertex sets retain multiplicity. -/
noncomputable def AnholcerConjecture28.edgePolynomial {K : Type*} [CommSemiring K] {n m : ℕ}
    (H : Fin m → Finset (Fin n)) (a : Fin m → Fin n → K) : MvPolynomial (Fin n) K :=
  ∏ e, ∑ v ∈ H e, C (a e v) * X v

/-- Conjecture 28 of Anholcer et al., for the given fully unbalanced polynomial. -/
def wishpool_target_prop : Prop :=
  ∀ (K : Type) [Field K] (n m : ℕ) [NeZero n]
    (H : Fin m → Finset (Fin n)) (a : Fin m → Fin n → K),
    (∀ e, 2 ≤ (H e).card) → (∀ e v, v ∈ H e → a e v ≠ 0) →
    (∀ e, ∃ u ∈ H e, ∃ v ∈ H e, a e u ≠ a e v) →
    AnholcerConjecture28.ATAtMost (AnholcerConjecture28.edgePolynomial H a)
      (2 * ⌈AnholcerConjecture28.density H⌉₊ + 1)
