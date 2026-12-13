import Target

open scoped Matrix BigOperators Kronecker ComplexOrder MatrixOrder

private theorem psdOfLDL {n : ℕ} (X L : Matrix (Fin n) (Fin n) ℚ) (d : Fin n → ℚ)
    (hd : ∀ k, 0 ≤ d k) (hX : ∀ i j, X i j = ∑ k, d k * L i k * L j k) :
    (X.map (fun x : ℚ => (x : ℂ))).PosSemidef := by
  let v (k : Fin n) : Fin n → ℂ := fun i => (L i k : ℂ)
  have hx : X.map (fun x : ℚ => (x : ℂ)) =
      ∑ k : Fin n, ((d k : ℚ) : ℝ) • Matrix.vecMulVec (v k) (star (v k)) := by
    ext i j
    change (↑(X i j) : ℂ) = _
    rw [hX i j, Matrix.sum_apply]
    push_cast
    apply Finset.sum_congr rfl
    intro k _
    simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, v, star_ratCast]
    rw [Algebra.smul_def]
    change _ = (↑((d k : ℚ) : ℝ) : ℂ) * _
    simp [mul_assoc]
  rw [hx]
  exact Matrix.posSemidef_sum _ fun k _ =>
    (Matrix.posSemidef_vecMulVec_self_star (v k)).smul (by exact_mod_cast hd k)

private theorem positiveTracePair {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace := by
  obtain ⟨S, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  rw [Matrix.star_eq_conjTranspose, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  exact (hA.mul_mul_conjTranspose_same S).trace_nonneg

private def primalRat : Matrix (Fin 8) (Fin 8) ℚ :=
  !![1/2, 0, 0, 0, 0, 3/16, 1/8, 0;
    0, 1/4, 0, 0, 1/16, 0, 0, 1/8;
    0, 0, 1/8, 0, 0, 0, 0, 3/16;
    0, 0, 0, 1/8, 0, 0, 1/16, 0;
    0, 1/16, 0, 0, 1/8, 0, 0, 0;
    3/16, 0, 0, 0, 0, 1/8, 0, 0;
    1/8, 0, 0, 1/16, 0, 0, 1/4, 0;
    0, 1/8, 3/16, 0, 0, 0, 0, 1/2]

private theorem primalRat_psd : (primalRat.map (fun x : ℚ => (x : ℂ))).PosSemidef := by
  let lower : Matrix (Fin 8) (Fin 8) ℚ :=
    !![1, 0, 0, 0, 0, 0, 0, 0;
    0, 1, 0, 0, 0, 0, 0, 0;
    0, 0, 1, 0, 0, 0, 0, 0;
    0, 0, 0, 1, 0, 0, 0, 0;
    0, 1/4, 0, 0, 1, 0, 0, 0;
    3/8, 0, 0, 0, 0, 1, 0, 0;
    1/4, 0, 0, 1/2, 0, -6/7, 1, 0;
    0, 1/2, 3/2, 0, -2/7, 0, 0, 1]
  let diagonal : Fin 8 → ℚ := ![1/2, 1/4, 1/8, 1/8, 7/64, 7/128, 33/224, 33/224]
  apply psdOfLDL primalRat lower diagonal
  · decide +kernel
  · intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel

private def dualRat : Matrix (Fin 8) (Fin 8) ℚ :=
  !![1, 0, 0, 0, 0, -4, 2, 0;
    0, 38, 0, 0, -47, 0, 0, 2;
    0, 0, 51, 0, -38, 0, 0, -4;
    0, 0, 0, 88, 0, -38, -47, 0;
    0, -47, -38, 0, 88, 0, 0, 0;
    -4, 0, 0, -38, 0, 51, 0, 0;
    2, 0, 0, -47, 0, 0, 38, 0;
    0, 2, -4, 0, 0, 0, 0, 1]

private theorem dualRat_psd : (dualRat.map (fun x : ℚ => (x : ℂ))).PosSemidef := by
  let lower : Matrix (Fin 8) (Fin 8) ℚ :=
    !![1, 0, 0, 0, 0, 0, 0, 0;
    0, 1, 0, 0, 0, 0, 0, 0;
    0, 0, 1, 0, 0, 0, 0, 0;
    0, 0, 0, 1, 0, 0, 0, 0;
    0, -47/38, -38/51, 0, 1, 0, 0, 0;
    -4, 0, 0, -19/44, 0, 1, 0, 0;
    2, 0, 0, -47/88, 0, -541/818, 1, 0;
    0, 1/19, -4/51, 0, -982/3013, 0, 0, 1]
  let diagonal : Fin 8 → ℚ := ![1, 38, 51, 88, 3013/1938, 409/22, 1253/1636, 1253/3013]
  apply psdOfLDL dualRat lower diagonal
  · decide +kernel
  · intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel

private abbrev Q := Fin 2
private abbrev Pair := Q × Q
private abbrev Triple := Q × (Q × Q)

private def pairIndex (x : Pair) : Fin 4 :=
  ⟨2 * x.1.val + x.2.val, by omega⟩

private def tripleIndex (x : Triple) : Fin 8 :=
  ⟨4 * x.1.val + 2 * x.2.1.val + x.2.2.val, by omega⟩

private def joint : Matrix Triple Triple ℂ :=
  (primalRat.map (fun x : ℚ => (x : ℂ))).submatrix tripleIndex tripleIndex

private def witness : Matrix Triple Triple ℂ :=
  (dualRat.map (fun x : ℚ => (x : ℂ))).submatrix tripleIndex tripleIndex

private def marginal (t u : ℝ) : Matrix Pair Pair ℂ :=
  (!![1-(t:ℂ), 0, 0, (t:ℂ); 0, (t:ℂ), (u:ℂ), 0;
      0, (u:ℂ), (t:ℂ), 0; (t:ℂ), 0, 0, 1-(t:ℂ)] : Matrix (Fin 4) (Fin 4) ℂ).submatrix
    pairIndex pairIndex

private theorem joint_trace (a b : Q) :
    (∑ c : Q × Q, joint (a,c) (b,c)) = if a = b then 1 else 0 := by
  fin_cases a <;> fin_cases b <;>
    norm_num [joint, tripleIndex, primalRat, Fintype.sum_prod_type, Fin.sum_univ_two]

private theorem joint_left (a b c d : Q) :
    (∑ e : Q, joint (a,(c,e)) (b,(d,e))) = marginal (1/4) 0 (a,c) (b,d) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [joint, tripleIndex, primalRat, marginal, pairIndex, Fin.sum_univ_two]

private theorem joint_right (a b c d : Q) :
    (∑ e : Q, joint (a,(e,c)) (b,(e,d))) = marginal (3/8) (1/8) (a,c) (b,d) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [joint, tripleIndex, primalRat, marginal, pairIndex, Fin.sum_univ_two]

private noncomputable def basisVector (i : Fin 6) : Q → ℂ :=
  ![![1,1], ![1,-1], ![1,Complex.I], ![1,-Complex.I], ![1,0], ![0,1]] i

private noncomputable def preparedState (i : Fin 6) : Matrix Q Q ℂ :=
  (if i.val < 4 then (1/2 : ℝ) else 1) •
    Matrix.vecMulVec (basisVector i) (star (basisVector i))

private def weight (t u : ℝ) (i : Fin 6) : ℝ :=
  if i.val < 2 then t + u else if i.val < 4 then t - u else 1 - 2*t

private noncomputable def effect (t u : ℝ) (i : Fin 6) : Matrix Q Q ℂ :=
  weight t u i • preparedState i

private theorem preparedState_psd (i : Fin 6) : (preparedState i).PosSemidef :=
  (Matrix.posSemidef_vecMulVec_self_star _).smul (by split_ifs <;> norm_num)

private theorem state_entry (i : Fin 6) (a b : Q) :
    preparedState i a b =
      ((if i.val < 4 then (1/2 : ℝ) else 1) : ℂ) *
        (basisVector i a * star (basisVector i b)) := by
  rw [preparedState, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
    Algebra.smul_def]
  split_ifs <;> rfl

private theorem effect_entry (t u : ℝ) (i : Fin 6) (a b : Q) :
    effect t u i a b = (weight t u i : ℂ) * preparedState i a b := by
  rw [effect, Matrix.smul_apply, Algebra.smul_def]
  rfl

private theorem preparedState_trace (i : Fin 6) : (preparedState i).trace = 1 := by
  fin_cases i <;>
    norm_num [Matrix.trace, Matrix.diag, Fin.sum_univ_two, state_entry, basisVector,
      Complex.I_sq, Complex.I_mul_I]

private theorem effects_sum (t u : ℝ) : ∑ i, effect t u i = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.sum_apply, effect_entry, weight, state_entry, basisVector,
      Fin.sum_univ_succ, Complex.I_mul_I] <;> ring

private theorem effect_preparation (t u : ℝ) (a b c d : Q) :
    marginal t u (a,c) (b,d) = ∑ i, effect t u i b a * preparedState i c d := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [effect_entry, weight, state_entry, basisVector, marginal, pairIndex,
      Fin.sum_univ_succ, Complex.I_mul_I] <;>
      ring_nf <;> simp [Complex.I_sq] <;> ring

private theorem marginal_trace (t u : ℝ) (a b : Q) :
    (∑ c : Q, marginal t u (a,c) (b,c)) = if a = b then 1 else 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [marginal, pairIndex, Fin.sum_univ_two]

private theorem effect_psd (t u : ℝ) (hplus : 0 ≤ t + u)
    (hminus : 0 ≤ t - u) (ht1 : t ≤ 1/2) (i : Fin 6) :
    (effect t u i).PosSemidef :=
  (preparedState_psd i).smul (by unfold weight; split_ifs <;> linarith)

private theorem marginal_psd (t u : ℝ) (hplus : 0 ≤ t + u)
    (hminus : 0 ≤ t - u) (ht1 : t ≤ 1/2) :
    (marginal t u).PosSemidef := by
  have heq : marginal t u = ∑ i, (effect t u i)ᵀ ⊗ₖ preparedState i := by
    ext ⟨a,c⟩ ⟨b,d⟩
    simpa [Matrix.sum_apply, Matrix.kronecker_apply] using effect_preparation t u a b c d
  rw [heq]
  exact Matrix.posSemidef_sum _ (fun i _ =>
    (effect_psd t u hplus hminus ht1 i).transpose.kronecker (preparedState_psd i))

private def partialTranspose (X : Matrix Triple Triple ℂ) : Matrix Triple Triple ℂ :=
  fun p q => X (q.1,p.2) (p.1,q.2)

private theorem partialTranspose_psd (X : Matrix Triple Triple ℂ)
    (r : ℕ) (E : Fin r → Matrix Q Q ℂ) (S : Fin r → Matrix (Q × Q) (Q × Q) ℂ)
    (hE : ∀ i, (E i).PosSemidef) (hS : ∀ i, (S i).PosSemidef)
    (hX : ∀ (a b : Q) (c d : Q × Q),
      X (a,c) (b,d) = ∑ i, E i b a * S i c d) :
    (partialTranspose X).PosSemidef := by
  have heq : partialTranspose X = ∑ i, E i ⊗ₖ S i := by
    ext ⟨a,c⟩ ⟨b,d⟩
    simpa [partialTranspose, Matrix.sum_apply, Matrix.kronecker_apply] using hX b a c d
  rw [heq]
  exact Matrix.posSemidef_sum _ fun i _ => (hE i).kronecker (hS i)

private theorem dual_pairing (X : Matrix Triple Triple ℂ)
    (hleft : ∀ (a b c d : Q),
      (∑ e : Q, X (a,(c,e)) (b,(d,e))) = marginal (1/4) 0 (a,c) (b,d))
    (hright : ∀ (a b c d : Q),
      (∑ e : Q, X (a,(e,c)) (b,(e,d))) = marginal (3/8) (1/8) (a,c) (b,d)) :
    ((partialTranspose X) * witness).trace = -(1/2 : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two, partialTranspose, witness, Matrix.submatrix_apply, Matrix.map_apply]
  norm_num [dualRat, tripleIndex]
  have hleft00 := hleft 0 0 0 0
  norm_num [marginal, pairIndex, Fin.sum_univ_two] at hleft00
  have hleft03 := hleft 1 0 0 1
  norm_num [marginal, pairIndex, Fin.sum_univ_two] at hleft03
  have hleft11 := hleft 0 0 1 1
  norm_num [marginal, pairIndex, Fin.sum_univ_two] at hleft11
  have hleft12 := hleft 1 0 1 0
  norm_num [marginal, pairIndex, Fin.sum_univ_two] at hleft12
  have hleft21 := hleft 0 1 0 1
  norm_num [marginal, pairIndex, Fin.sum_univ_two] at hleft21
  have hleft22 := hleft 1 1 0 0
  norm_num [marginal, pairIndex, Fin.sum_univ_two] at hleft22
  have hleft30 := hleft 0 1 1 0
  norm_num [marginal, pairIndex, Fin.sum_univ_two] at hleft30
  have hleft33 := hleft 1 1 1 1
  norm_num [marginal, pairIndex, Fin.sum_univ_two] at hleft33
  have hright00 := hright 0 0 0 0
  norm_num [marginal, pairIndex, Fin.sum_univ_two] at hright00
  have hright03 := hright 1 0 0 1
  norm_num [marginal, pairIndex, Fin.sum_univ_two] at hright03
  have hright11 := hright 0 0 1 1
  norm_num [marginal, pairIndex, Fin.sum_univ_two] at hright11
  have hright12 := hright 1 0 1 0
  norm_num [marginal, pairIndex, Fin.sum_univ_two] at hright12
  have hright21 := hright 0 1 0 1
  norm_num [marginal, pairIndex, Fin.sum_univ_two] at hright21
  have hright22 := hright 1 1 0 0
  norm_num [marginal, pairIndex, Fin.sum_univ_two] at hright22
  have hright30 := hright 0 1 1 0
  norm_num [marginal, pairIndex, Fin.sum_univ_two] at hright30
  have hright33 := hright 1 1 1 1
  norm_num [marginal, pairIndex, Fin.sum_univ_two] at hright33
  linear_combination (-2 : ℂ) * hleft00 +
    (2 : ℂ) * hleft03 +
    (48 : ℂ) * hleft11 +
    (-38 : ℂ) * hleft12 +
    (-38 : ℂ) * hleft21 +
    (48 : ℂ) * hleft22 +
    (2 : ℂ) * hleft30 +
    (-2 : ℂ) * hleft33 +
    (3 : ℂ) * hright00 +
    (-4 : ℂ) * hright03 +
    (40 : ℂ) * hright11 +
    (-47 : ℂ) * hright12 +
    (-47 : ℂ) * hright21 +
    (40 : ℂ) * hright22 +
    (-4 : ℂ) * hright30 +
    (3 : ℂ) * hright33

private theorem no_classical_joint (X : Matrix Triple Triple ℂ)
    (hleft : ∀ (a b c d : Q),
      (∑ e : Q, X (a,(c,e)) (b,(d,e))) = marginal (1/4) 0 (a,c) (b,d))
    (hright : ∀ (a b c d : Q),
      (∑ e : Q, X (a,(e,c)) (b,(e,d))) = marginal (3/8) (1/8) (a,c) (b,d))
    (r : ℕ) (E : Fin r → Matrix Q Q ℂ) (S : Fin r → Matrix (Q × Q) (Q × Q) ℂ)
    (hE : ∀ i, (E i).PosSemidef) (hS : ∀ i, (S i).PosSemidef)
    (hX : ∀ (a b : Q) (c d : Q × Q),
      X (a,c) (b,d) = ∑ i, E i b a * S i c d) : False := by
  have hP := partialTranspose_psd X r E S hE hS hX
  have hW : witness.PosSemidef := dualRat_psd.submatrix tripleIndex
  have h := positiveTracePair hP hW
  rw [dual_pairing X hleft hright] at h
  have hReal := (Complex.nonneg_iff.mp h).1
  norm_num at hReal

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨2, 2, 2, by decide, by decide, by decide,
    marginal (1/4) 0, marginal (3/8) (1/8), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨marginal_psd _ _ (by norm_num) (by norm_num) (by norm_num), marginal_trace _ _⟩
  · exact ⟨6, effect _ _, preparedState,
      effect_psd _ _ (by norm_num) (by norm_num) (by norm_num),
      effects_sum _ _, fun i => ⟨preparedState_psd i, preparedState_trace i⟩,
      effect_preparation _ _⟩
  · exact ⟨marginal_psd _ _ (by norm_num) (by norm_num) (by norm_num), marginal_trace _ _⟩
  · exact ⟨6, effect _ _, preparedState,
      effect_psd _ _ (by norm_num) (by norm_num) (by norm_num),
      effects_sum _ _, fun i => ⟨preparedState_psd i, preparedState_trace i⟩,
      effect_preparation _ _⟩
  · exact ⟨joint, ⟨primalRat_psd.submatrix tripleIndex, joint_trace⟩, joint_left, joint_right⟩
  · intro X hjoint hclassical
    obtain ⟨_, hl, hr⟩ := hjoint
    obtain ⟨r, E, S, hE, _, hS, hX⟩ := hclassical
    exact no_classical_joint X hl hr r E S hE (fun i => (hS i).1) hX
