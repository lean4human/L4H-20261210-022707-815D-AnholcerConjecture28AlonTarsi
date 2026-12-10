import Mathlib
import Target

/-! Disproof of Conjecture 28. Over `ZMod 3`, take three copies of the edge `{0, 1, 2}` with
weights `(1, 1, -1)`. The edge polynomial is `(X 0 + X 1 - X 2) ^ 3 = X 0 ^ 3 + X 1 ^ 3 - X 2 ^ 3`
(Frobenius) and the density is `1`, so the conjectured bound asks for a top-degree monomial with
all exponents below `3`. There is none.

The argument is adapted from `D5/S3/Combinatorics/Hypergraphs/AlonTarsiRefutation.lean` in
the-omega-institute/trureturing at commit 2882afff00aba75d4fbf75339d3ca237942c4588
(Apache License 2.0), rewritten against the definitions of this topic's frozen target. -/

open MvPolynomial AnholcerConjecture28

/-- Three occurrences of the full edge `{0, 1, 2}`. -/
def anholcer_edge : Fin 3 → Finset (Fin 3) := fun _ => Finset.univ

/-- Weights `1, 1, -1` on the vertices `0, 1, 2`. -/
def anholcer_coefficient (v : Fin 3) : ZMod 3 := if v = 2 then -1 else 1

noncomputable def anholcer_polynomial : MvPolynomial (Fin 3) (ZMod 3) := (X 0 + X 1 - X 2) ^ 3

theorem anholcer_admissible_edges : ∀ e, 2 ≤ (anholcer_edge e).card := by
  intro e
  norm_num [anholcer_edge]

theorem anholcer_density_one : density anholcer_edge = 1 := by
  unfold AnholcerConjecture28.density
  apply le_antisymm
  · exact Finset.sup'_le _ _ (by
      intro S _
      by_cases hS : S = Finset.univ
      · subst S
        norm_num [edgeCount, anholcer_edge]
      · have hn : ¬ Finset.univ ⊆ S := by simpa using hS
        simp [edgeCount, anholcer_edge, hn])
  · exact Finset.le_sup'_of_le _ (b := (Finset.univ : Finset (Fin 3)))
      (by simp) (by norm_num [edgeCount, anholcer_edge])

theorem anholcer_coefficients_nonzero : ∀ v, anholcer_coefficient v ≠ 0 := by
  intro v
  fin_cases v <;> decide

theorem anholcer_fully_unbalanced : ∀ e : Fin 3,
    ∃ u ∈ anholcer_edge e, ∃ v ∈ anholcer_edge e, anholcer_coefficient u ≠ anholcer_coefficient v := by
  intro e
  refine ⟨0, Finset.mem_univ _, 2, Finset.mem_univ _, ?_⟩
  decide

theorem anholcer_polynomial_from_edges :
    anholcer_polynomial = ∏ e : Fin 3, ∑ v ∈ anholcer_edge e,
      (C (anholcer_coefficient v) * X v : MvPolynomial (Fin 3) (ZMod 3)) := by
  simp [anholcer_polynomial, anholcer_edge, anholcer_coefficient, Fin.sum_univ_succ]
  ring

theorem anholcer_frobenius : anholcer_polynomial = X 0 ^ 3 + X 1 ^ 3 - X 2 ^ 3 := by
  unfold anholcer_polynomial
  rw [sub_pow_char, add_pow_char]

theorem anholcer_small_coeff_zero (d : Fin 3 →₀ ℕ) (hd : ∀ i, d i ≤ 2) :
    anholcer_polynomial.coeff d = 0 := by
  have h (i : Fin 3) : Finsupp.single i 3 ≠ d := by
    intro he
    have hi := hd i
    rw [← he, Finsupp.single_eq_same] at hi
    omega
  simp [anholcer_frobenius, coeff_X_pow, h]

theorem anholcer_not_AT_three : ¬ ATAtMost anholcer_polynomial 3 := by
  rintro ⟨d, hd, _, hb⟩
  have hs : ∀ i, d i ≤ 2 := by
    intro i
    have hi := hb i
    omega
  exact hd (anholcer_small_coeff_zero d hs)

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h28
  have h3 : 2 * ⌈(1 : ℚ)⌉₊ + 1 = 3 := by norm_num
  have hpoly : edgePolynomial anholcer_edge (fun _ => anholcer_coefficient) =
      anholcer_polynomial := anholcer_polynomial_from_edges.symm
  have hfail : ¬ ATAtMost (edgePolynomial anholcer_edge (fun _ => anholcer_coefficient))
      (2 * ⌈density anholcer_edge⌉₊ + 1) := by
    rw [anholcer_density_one, h3, hpoly]
    exact anholcer_not_AT_three
  exact hfail (h28 (ZMod 3) 3 3 anholcer_edge (fun _ => anholcer_coefficient)
    anholcer_admissible_edges (fun _ v _ => anholcer_coefficients_nonzero v)
    anholcer_fully_unbalanced)
