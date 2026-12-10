import Target

open Matrix Module Set
open scoped BigOperators ComplexConjugate

private noncomputable def exteriorBasis (d k : ℕ) :
    Basis (powersetCard (Fin d) k) ℂ (⋀[ℂ]^k (Fin d → ℂ)) :=
  (Pi.basisFun ℂ (Fin d)).exteriorPower k

private noncomputable def compoundMatrix {m n : ℕ} (k : ℕ) (A : Matrix (Fin m) (Fin n) ℂ) :
    Matrix (powersetCard (Fin m) k) (powersetCard (Fin n) k) ℂ :=
  LinearMap.toMatrix (exteriorBasis n k) (exteriorBasis m k) (exteriorPower.map k A.toLin')

private theorem compoundMatrix_mul {m n p k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℂ) (B : Matrix (Fin n) (Fin p) ℂ) :
    compoundMatrix k (A * B) = compoundMatrix k A * compoundMatrix k B := by
  unfold compoundMatrix
  rw [Matrix.toLin'_mul A B, exteriorPower.map_comp,
    LinearMap.toMatrix_comp (exteriorBasis p k) (exteriorBasis n k) (exteriorBasis m k)]

private theorem compoundMatrix_entry {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (s : powersetCard (Fin m) k) (t : powersetCard (Fin n) k) :
    compoundMatrix k A s t =
      (A.submatrix (powersetCard.ofFinEmbEquiv.symm s)
        (powersetCard.ofFinEmbEquiv.symm t)).det := by
  unfold compoundMatrix
  rw [LinearMap.toMatrix_apply]
  unfold exteriorBasis
  rw [exteriorPower.basis_apply, exteriorPower.basis_repr_apply,
    exteriorPower.map_apply_ιMulti_family]
  rw [exteriorPower.ιMulti_family, exteriorPower.ιMultiDual_apply_ιMulti,
    ← Matrix.det_transpose
      (A.submatrix (powersetCard.ofFinEmbEquiv.symm s) (powersetCard.ofFinEmbEquiv.symm t))]
  apply congrArg Matrix.det
  ext i j
  simp [Matrix.toLin'_apply]

private theorem compoundMatrix_adjoint {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    compoundMatrix k Aᴴ = (compoundMatrix k A)ᴴ := by
  ext s t
  rw [Matrix.conjTranspose_apply, compoundMatrix_entry, compoundMatrix_entry,
    ← Matrix.det_conjTranspose]
  congr 1

private noncomputable def fullRows (k : ℕ) : powersetCard (Fin k) k :=
  powersetCard.ofFinEmbEquiv (OrderIso.refl (Fin k)).toOrderEmbedding

private theorem compoundMatrix_full {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) :
    compoundMatrix k A (fullRows k) (fullRows k) = A.det := by
  rw [compoundMatrix_entry]
  simp only [fullRows, Equiv.symm_apply_apply]
  congr 1

private theorem norm_sq_star_sum_le {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    ‖∑ i, star (u i) * v i‖ ^ 2 ≤ (∑ i, ‖u i‖ ^ 2) * ∑ i, ‖v i‖ ^ 2 := by
  have htriangle : ‖∑ i, star (u i) * v i‖ ≤ ∑ i, ‖u i‖ * ‖v i‖ := by
    calc
      _ ≤ ∑ i, ‖star (u i) * v i‖ := norm_sum_le _ _
      _ = _ := by simp only [norm_mul, norm_star]
  have hsquare := pow_le_pow_left₀ (norm_nonneg _) htriangle 2
  exact hsquare.trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

private theorem det_adjoint_product {m k : ℕ} (U V : Matrix (Fin m) (Fin k) ℂ) :
    (Uᴴ * V).det =
      ∑ s, star (compoundMatrix k U s (fullRows k)) * compoundMatrix k V s (fullRows k) := by
  rw [← compoundMatrix_full (Uᴴ * V), compoundMatrix_mul, compoundMatrix_adjoint, Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply]

private theorem gramDet_re {m k : ℕ} (U : Matrix (Fin m) (Fin k) ℂ) :
    (Uᴴ * U).det.re = ∑ s, ‖compoundMatrix k U s (fullRows k)‖ ^ 2 := by
  rw [det_adjoint_product]
  simp only [Complex.re_sum, Complex.star_def, mul_comm (conj _), Complex.mul_conj,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem wishpool_solution : wishpool_target_prop := by
  intro m k U V
  rw [det_adjoint_product, gramDet_re, gramDet_re]
  exact norm_sq_star_sum_le _ _
