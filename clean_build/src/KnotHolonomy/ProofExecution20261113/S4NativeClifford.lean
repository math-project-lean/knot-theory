import KnotHolonomy.ProofExecution20261113.S4OutwardNativeOrientation
import KnotHolonomy.ProofExecution20261113.S4AmbientClifford

/-! Unverified B98 consumer draft. B92 actual qualified supply is pending. -/
noncomputable section
open scoped BigOperators InnerProductSpace Manifold ContDiff Matrix ComplexConjugate
open Module
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.S4NativeClifford

abbrev E4 := S4StereographicMetric.E4
abbrev E5 := S4StereographicMetric.E5
abbrev S4 := S4StereographicMetric.S4
abbrev M := Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ

run_cmd do let err ← IO.getStderr; err.putStrLn "B98:BEGIN:NOT_PASS"; err.flush

noncomputable def nativeClifford (p : S4) (v : TangentSpace (𝓡 4) p) : M :=
  S4AmbientClifford.G (p : E5) * S4AmbientClifford.G (S4OutwardNativeOrientation.ambientColumn p v)

theorem nativeClifford_full_value : nativeClifford =
  (fun (p : S4) (v : TangentSpace (𝓡 4) p) =>
    S4AmbientClifford.G (p : E5) * S4AmbientClifford.G (S4OutwardNativeOrientation.ambientColumn p v)) := by rfl

private theorem chart_cover (p : S4) :
    ∃ (c : Bool) (x : E4), S4StereographicMetric.sphereMap c x = p := by
  by_cases hp : (p : E5) ≠ -RoundS4CyclicGeometry.north
  · refine ⟨false, RoundS4CyclicGeometry.chartZeroOPH p, ?_⟩
    rw [← S4StereographicTransitionPositive.actual_chart_transition.1]
    exact RoundS4CyclicGeometry.chartZero_leftInverse p hp
  · have hn : (p : E5) ≠ RoundS4CyclicGeometry.north := by
      intro heq
      have hnorth : -RoundS4CyclicGeometry.north ≠ RoundS4CyclicGeometry.north := by
        intro he
        have hz := congrArg (fun v : E5 => v 0) he
        norm_num [RoundS4CyclicGeometry.north, EuclideanSpace.single_apply] at hz
      exact hnorth ((not_ne_iff.mp hp).symm.trans heq)
    refine ⟨true, RoundS4CyclicGeometry.chartInfinityOPH p, ?_⟩
    rw [← S4StereographicTransitionPositive.actual_chart_transition.2.1]
    exact RoundS4CyclicGeometry.chartInfinity_leftInverse p hn

private theorem tangent_orthogonal (p : S4) (v : TangentSpace (𝓡 4) p) :
    ⟪(p : E5), S4OutwardNativeOrientation.ambientColumn p v⟫_ℝ = 0 := by
  obtain ⟨c, x, h⟩ := chart_cover p
  subst p
  let b := S4OutwardNativeOrientation.chartTangentBasis c x
  have hb (i : Fin 4) :
      ⟪(S4StereographicMetric.sphereMap c x : E5),
        S4OutwardNativeOrientation.ambientColumn (S4StereographicMetric.sphereMap c x) (b i)⟫_ℝ = 0 := by
    rw [show b i = S4StereographicMetric.nativeTangent c x (S4StereographicMetric.basis i) from
      S4OutwardNativeOrientation.chartTangentBasis_apply c x i]
    rw [S4OutwardNativeOrientation.actual_chart_column]
    exact (S4StereographicMetric.native_metric c x (S4StereographicMetric.basis i)
      (S4StereographicMetric.basis i)).2.1
  let L := (NormedSpace.fromTangentSpace (𝕜 := ℝ) (S4StereographicMetric.sphereMap c x : E5)).toContinuousLinearMap ∘L
    mfderiv (𝓡 4) 𝓘(ℝ, E5) ((↑) : S4 → E5) (S4StereographicMetric.sphereMap c x)
  change ∀ i, ⟪(S4StereographicMetric.sphereMap c x : E5), L (b i)⟫_ℝ = 0 at hb
  change ⟪(S4StereographicMetric.sphereMap c x : E5), L v⟫_ℝ = 0
  conv_lhs => rw [← Basis.sum_repr b v]
  simp only [map_sum, map_smul, inner_sum, inner_smul_right, hb, mul_zero, Finset.sum_const_zero]

run_cmd do let err ← IO.getStderr; err.putStrLn "B98:TANGENCY:NOT_PASS"; err.flush

private theorem ambient_anticomm (x y : E5) :
    S4AmbientClifford.G x * S4AmbientClifford.G y +
      S4AmbientClifford.G y * S4AmbientClifford.G x =
      ((2 : ℂ) * (⟪x, y⟫_ℝ : ℂ)) • (1 : M) := by
  have h := S4AmbientClifford.ambient_clifford.1 x y
  simpa [PiLp.inner_apply, Real.inner_apply, map_sum, mul_comm] using h

private theorem pointwise (p : S4) (v w : TangentSpace (𝓡 4) p) :
  (nativeClifford p v * nativeClifford p w + nativeClifford p w * nativeClifford p v =
    ((-2 : ℂ) * (S4StereographicMetric.roundInner p v w : ℂ)) • (1 : M)) ∧
  ((nativeClifford p v)ᴴ = -nativeClifford p v) ∧
  (S4AmbientClifford.G (p : E5) * nativeClifford p v =
    -(nativeClifford p v * S4AmbientClifford.G (p : E5))) ∧
  (S4AmbientClifford.Pminus p * nativeClifford p v = nativeClifford p v * S4AmbientClifford.Pplus p) ∧
  (S4AmbientClifford.Pplus p * nativeClifford p v = nativeClifford p v * S4AmbientClifford.Pminus p) := by
  let a := S4AmbientClifford.G (p : E5)
  let b := S4AmbientClifford.G (S4OutwardNativeOrientation.ambientColumn p v)
  let c := S4AmbientClifford.G (S4OutwardNativeOrientation.ambientColumn p w)
  have haa : a * a = 1 := (S4AmbientClifford.ambient_clifford.2.2 p).1
  have hab : a * b + b * a = 0 := by
    simpa [a, b, tangent_orthogonal p v] using ambient_anticomm (p : E5) (S4OutwardNativeOrientation.ambientColumn p v)
  have hac : a * c + c * a = 0 := by
    simpa [a, c, tangent_orthogonal p w] using ambient_anticomm (p : E5) (S4OutwardNativeOrientation.ambientColumn p w)
  have hbc : b * c + c * b =
      ((2 : ℂ) * (S4StereographicMetric.roundInner p v w : ℂ)) • (1 : M) := by
    simpa [b, c, S4StereographicMetric.roundInner, S4OutwardNativeOrientation.ambientColumn] using
      ambient_anticomm (S4OutwardNativeOrientation.ambientColumn p v) (S4OutwardNativeOrientation.ambientColumn p w)
  have hba : b * a = -(a * b) := add_eq_zero_iff_eq_neg.mp (by simpa [add_comm] using hab)
  have hca : c * a = -(a * c) := add_eq_zero_iff_eq_neg.mp (by simpa [add_comm] using hac)
  have hgrade : a * (a * b) = -((a * b) * a) := by
    calc
      a * (a * b) = b := by rw [← mul_assoc, haa, one_mul]
      _ = -((a * b) * a) := by rw [mul_assoc, hba, mul_neg, ← mul_assoc, haa, one_mul, neg_neg]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change (a*b)*(a*c)+(a*c)*(a*b) = _
    calc
      (a*b)*(a*c)+(a*c)*(a*b) = -(b*c+c*b) := by
        rw [show (a*b)*(a*c) = -(b*c) by rw [mul_assoc, ← mul_assoc b a c, hba, neg_mul, mul_neg, ← mul_assoc a (a*b) c, ← mul_assoc a a b, haa, one_mul],
            show (a*c)*(a*b) = -(c*b) by rw [mul_assoc, ← mul_assoc c a b, hca, neg_mul, mul_neg, ← mul_assoc a (a*c) b, ← mul_assoc a a c, haa, one_mul]]
        abel
      _ = _ := by rw [hbc]; simp only [← neg_smul]; congr 1 <;> ring
  · change (a*b)ᴴ = -(a*b)
    rw [Matrix.conjTranspose_mul, S4AmbientClifford.ambient_clifford.2.1,
      S4AmbientClifford.ambient_clifford.2.1]
    exact hba
  · exact hgrade
  · change ((1/2:ℂ) • (1-a)) * (a*b) = (a*b) * ((1/2:ℂ) • (1+a))
    simp only [smul_mul_assoc, mul_smul_comm, sub_mul, mul_add, one_mul, mul_one, hgrade]
    first | module
  · change ((1/2:ℂ) • (1+a)) * (a*b) = (a*b) * ((1/2:ℂ) • (1-a))
    simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_sub, one_mul, mul_one, hgrade]
    first | module

run_cmd do let err ← IO.getStderr; err.putStrLn "B98:POINTWISE:NOT_PASS"; err.flush

private theorem rotation (θ : ℝ) (p : S4) (v : TangentSpace (𝓡 4) p) :
  S4AmbientClifford.U θ * nativeClifford p v * S4AmbientClifford.U (-θ) =
  nativeClifford (RoundS4CyclicGeometry.sphereRotate θ p)
    ((mfderiv (𝓡 4) (𝓡 4) (RoundS4CyclicGeometry.sphereRotate θ) p) v) := by
  have hu := S4AmbientClifford.spin_rotation.2.2.1 θ
  have hr := S4AmbientClifford.spin_rotation.2.2.2.2.2.1 θ
  have hc : S4OutwardNativeOrientation.ambientColumn (RoundS4CyclicGeometry.sphereRotate θ p)
      ((mfderiv (𝓡 4) (𝓡 4) (RoundS4CyclicGeometry.sphereRotate θ) p) v) =
      RoundS4CyclicGeometry.ambientRotate θ (S4OutwardNativeOrientation.ambientColumn p v) := by
    exact RoundS4CyclicGeometry.sphereRotate_mfderiv_coe θ p v
  unfold nativeClifford
  rw [hc]
  change _ = S4AmbientClifford.G (RoundS4CyclicGeometry.ambientRotate θ (p : E5)) * _
  rw [← hr (p : E5), ← hr (S4OutwardNativeOrientation.ambientColumn p v)]
  calc
    _ = S4AmbientClifford.U θ * S4AmbientClifford.G (p : E5) *
      (S4AmbientClifford.U (-θ) * S4AmbientClifford.U θ) *
      S4AmbientClifford.G (S4OutwardNativeOrientation.ambientColumn p v) * S4AmbientClifford.U (-θ) := by
        have hui := S4AmbientClifford.spin_rotation.2.2.1 (-θ)
        simp only [neg_neg] at hui
        rw [hui]; simp only [mul_one]; noncomm_ring
    _ = _ := by noncomm_ring

theorem native_clifford_contract :
  (∀ (p : S4) (v : TangentSpace (𝓡 4) p),
    ⟪(p : E5), S4OutwardNativeOrientation.ambientColumn p v⟫_ℝ = 0) ∧
  (∀ (p : S4) (v w : TangentSpace (𝓡 4) p),
    (nativeClifford p v * nativeClifford p w + nativeClifford p w * nativeClifford p v =
      ((-2 : ℂ) * (S4StereographicMetric.roundInner p v w : ℂ)) • (1 : M)) ∧
    ((nativeClifford p v)ᴴ = -nativeClifford p v) ∧
    (S4AmbientClifford.G (p : E5) * nativeClifford p v = -(nativeClifford p v * S4AmbientClifford.G (p : E5))) ∧
    (S4AmbientClifford.Pminus p * nativeClifford p v = nativeClifford p v * S4AmbientClifford.Pplus p) ∧
    (S4AmbientClifford.Pplus p * nativeClifford p v = nativeClifford p v * S4AmbientClifford.Pminus p)) ∧
  (∀ (θ : ℝ) (p : S4) (v : TangentSpace (𝓡 4) p),
    S4AmbientClifford.U θ * nativeClifford p v * S4AmbientClifford.U (-θ) =
    nativeClifford (RoundS4CyclicGeometry.sphereRotate θ p)
      ((mfderiv (𝓡 4) (𝓡 4) (RoundS4CyclicGeometry.sphereRotate θ) p) v)) := by
  exact ⟨tangent_orthogonal, pointwise, rotation⟩

run_cmd do let err ← IO.getStderr; err.putStrLn "B98:BASE_COMPLETE:NOT_PASS"; err.flush

namespace OutwardVolume


abbrev E5 := S4StereographicMetric.E5
abbrev S4 := S4StereographicMetric.S4
abbrev M := Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ

run_cmd do let err ← IO.getStderr; err.putStrLn "B99:BEGIN:NOT_PASS"; err.flush

/-- The literal ambient Gamma map, regarded as a real linear map. -/
private def Glin : E5 →ₗ[ℝ] M where
  toFun := S4AmbientClifford.G
  map_add' := by
    intro x y
    simp [S4AmbientClifford.G, Finset.sum_add_distrib, add_smul]
  map_smul' := by
    intro r x
    simp only [S4AmbientClifford.G, PiLp.smul_apply, Complex.ofReal_mul, Finset.smul_sum, ← smul_assoc, Complex.real_smul, smul_eq_mul, RingHom.id_apply]

private def F5 : MultilinearMap ℝ (fun _ : Fin 5 => E5) M :=
  (MultilinearMap.mkPiAlgebraFin ℝ 5 M).compLinearMap (fun _ => Glin)

private def Alt5 : E5 [⋀^Fin 5]→ₗ[ℝ] M := F5.alternatization

private theorem Glin_value (x : E5) : Glin x = S4AmbientClifford.G x := rfl

private theorem F5_value (x : Fin 5 → E5) :
    F5 x = S4AmbientClifford.G (x 0) * S4AmbientClifford.G (x 1) *
      S4AmbientClifford.G (x 2) * S4AmbientClifford.G (x 3) *
      S4AmbientClifford.G (x 4) := by
  simp [F5, MultilinearMap.mkPiAlgebraFin_apply, List.ofFn_succ,
    Glin_value, mul_assoc]

run_cmd do let err ← IO.getStderr; err.putStrLn "B99:MULTILINEAR:NOT_PASS"; err.flush

private def stdBasis : Basis (Fin 5) ℝ E5 :=
  (EuclideanSpace.basisFun (Fin 5) ℝ).toBasis

/-- Matrix-valued basis expansion; no scalar-codomain determinant lemma is used. -/
private theorem Alt5_basis_factor :
    Alt5 = stdBasis.det.smulRight (Alt5 stdBasis) := by
  apply Module.Basis.ext_alternating stdBasis
  intro v hv
  let σ : Equiv.Perm (Fin 5) := Equiv.ofBijective v
    ((Finite.injective_iff_bijective).mp hv)
  change Alt5 ((fun i => stdBasis i) ∘ σ) =
    (stdBasis.det.smulRight (Alt5 stdBasis)) ((fun i => stdBasis i) ∘ σ)
  rw [AlternatingMap.map_perm, AlternatingMap.map_perm]
  simp [Basis.det_self]


private theorem frame_anticomm (x : Fin 5 → E5)
    (hx : ∀ i j, ⟪x i, x j⟫_ℝ = if i = j then 1 else 0)
    (i j : Fin 5) (hij : i ≠ j) :
    S4AmbientClifford.G (x i) * S4AmbientClifford.G (x j) =
      -(S4AmbientClifford.G (x j) * S4AmbientClifford.G (x i)) := by
  have hi := hx i j
  simp only [if_neg hij] at hi
  have h : S4AmbientClifford.G (x i) * S4AmbientClifford.G (x j) +
      S4AmbientClifford.G (x j) * S4AmbientClifford.G (x i) = 0 := by
    simpa [hi] using ambient_anticomm (x i) (x j)
  exact add_eq_zero_iff_eq_neg.mp h

private theorem frame_swap (x : Fin 5 → E5)
    (hx : ∀ i j, ⟪x i, x j⟫_ℝ = if i = j then 1 else 0)
    (i j : Fin 5) (hij : i ≠ j) :
    F5 (x ∘ Equiv.swap i j) = -F5 x := by
  have h10 := frame_anticomm x hx (1 : Fin 5) (0 : Fin 5) (by decide)
  have h10r (z : M) :
      S4AmbientClifford.G (x 1) * (S4AmbientClifford.G (x 0) * z) =
      -(S4AmbientClifford.G (x 0) * (S4AmbientClifford.G (x 1) * z)) := by
    rw [← mul_assoc, h10, neg_mul, mul_assoc]
  have h20 := frame_anticomm x hx (2 : Fin 5) (0 : Fin 5) (by decide)
  have h20r (z : M) :
      S4AmbientClifford.G (x 2) * (S4AmbientClifford.G (x 0) * z) =
      -(S4AmbientClifford.G (x 0) * (S4AmbientClifford.G (x 2) * z)) := by
    rw [← mul_assoc, h20, neg_mul, mul_assoc]
  have h21 := frame_anticomm x hx (2 : Fin 5) (1 : Fin 5) (by decide)
  have h21r (z : M) :
      S4AmbientClifford.G (x 2) * (S4AmbientClifford.G (x 1) * z) =
      -(S4AmbientClifford.G (x 1) * (S4AmbientClifford.G (x 2) * z)) := by
    rw [← mul_assoc, h21, neg_mul, mul_assoc]
  have h30 := frame_anticomm x hx (3 : Fin 5) (0 : Fin 5) (by decide)
  have h30r (z : M) :
      S4AmbientClifford.G (x 3) * (S4AmbientClifford.G (x 0) * z) =
      -(S4AmbientClifford.G (x 0) * (S4AmbientClifford.G (x 3) * z)) := by
    rw [← mul_assoc, h30, neg_mul, mul_assoc]
  have h31 := frame_anticomm x hx (3 : Fin 5) (1 : Fin 5) (by decide)
  have h31r (z : M) :
      S4AmbientClifford.G (x 3) * (S4AmbientClifford.G (x 1) * z) =
      -(S4AmbientClifford.G (x 1) * (S4AmbientClifford.G (x 3) * z)) := by
    rw [← mul_assoc, h31, neg_mul, mul_assoc]
  have h32 := frame_anticomm x hx (3 : Fin 5) (2 : Fin 5) (by decide)
  have h32r (z : M) :
      S4AmbientClifford.G (x 3) * (S4AmbientClifford.G (x 2) * z) =
      -(S4AmbientClifford.G (x 2) * (S4AmbientClifford.G (x 3) * z)) := by
    rw [← mul_assoc, h32, neg_mul, mul_assoc]
  have h40 := frame_anticomm x hx (4 : Fin 5) (0 : Fin 5) (by decide)
  have h40r (z : M) :
      S4AmbientClifford.G (x 4) * (S4AmbientClifford.G (x 0) * z) =
      -(S4AmbientClifford.G (x 0) * (S4AmbientClifford.G (x 4) * z)) := by
    rw [← mul_assoc, h40, neg_mul, mul_assoc]
  have h41 := frame_anticomm x hx (4 : Fin 5) (1 : Fin 5) (by decide)
  have h41r (z : M) :
      S4AmbientClifford.G (x 4) * (S4AmbientClifford.G (x 1) * z) =
      -(S4AmbientClifford.G (x 1) * (S4AmbientClifford.G (x 4) * z)) := by
    rw [← mul_assoc, h41, neg_mul, mul_assoc]
  have h42 := frame_anticomm x hx (4 : Fin 5) (2 : Fin 5) (by decide)
  have h42r (z : M) :
      S4AmbientClifford.G (x 4) * (S4AmbientClifford.G (x 2) * z) =
      -(S4AmbientClifford.G (x 2) * (S4AmbientClifford.G (x 4) * z)) := by
    rw [← mul_assoc, h42, neg_mul, mul_assoc]
  have h43 := frame_anticomm x hx (4 : Fin 5) (3 : Fin 5) (by decide)
  have h43r (z : M) :
      S4AmbientClifford.G (x 4) * (S4AmbientClifford.G (x 3) * z) =
      -(S4AmbientClifford.G (x 3) * (S4AmbientClifford.G (x 4) * z)) := by
    rw [← mul_assoc, h43, neg_mul, mul_assoc]
  fin_cases i <;> fin_cases j <;>
    norm_num [F5_value, Function.comp_apply, Equiv.swap_apply_def,
      Fin.isValue, Fin.ext_iff, reduceCtorEq, ↓reduceIte, not_false_eq_true, not_true_eq_false,
      mul_assoc, h10r, h10, h20r, h20, h21r, h21, h30r, h30, h31r, h31, h32r, h32, h40r, h40, h41r, h41, h42r, h42, h43r, h43, neg_mul, mul_neg, neg_neg] at *

private theorem frame_perm (x : Fin 5 → E5)
    (hx : ∀ i j, ⟪x i, x j⟫_ℝ = if i = j then 1 else 0)
    (σ : Equiv.Perm (Fin 5)) :
    F5 (x ∘ σ) = Equiv.Perm.sign σ • F5 x := by
  induction σ using Equiv.Perm.swap_induction_on generalizing x with
  | one => simp
  | swap_mul σ i j hij ih =>
    have hx' : ∀ k l, ⟪(x ∘ Equiv.swap i j) k, (x ∘ Equiv.swap i j) l⟫_ℝ =
        if k = l then 1 else 0 := by
      intro k l
      simpa [Function.comp_apply, (Equiv.swap i j).injective.eq_iff] using hx (Equiv.swap i j k) (Equiv.swap i j l)
    have hs := frame_swap x hx i j hij
    have h := ih (x ∘ Equiv.swap i j) hx'
    rw [hs] at h
    simpa [Equiv.Perm.mul_apply, Function.comp_def, Equiv.Perm.sign_mul,
      Equiv.Perm.sign_swap hij, smul_neg] using h

private theorem Alt5_frame (x : Fin 5 → E5)
    (hx : ∀ i j, ⟪x i, x j⟫_ℝ = if i = j then 1 else 0) :
    Alt5 x = (120 : ℝ) • F5 x := by
  rw [Alt5, MultilinearMap.alternatization_apply]
  simp only [MultilinearMap.domDomCongr_apply]
  change (∑ σ : Equiv.Perm (Fin 5), Equiv.Perm.sign σ • F5 (x ∘ σ)) = _
  simp_rw [frame_perm x hx]
  simp [smul_smul, ← Units.smul_def, Fintype.card_perm]
  norm_num [Nat.factorial, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℝ]
  rw [ofNat_smul_eq_nsmul, nsmul_eq_mul]
  simp only [Nat.cast_ofNat]

private theorem stdBasis_orthonormal :
    ∀ i j : Fin 5, ⟪stdBasis i, stdBasis j⟫_ℝ = if i = j then 1 else 0 := by
  intro i j
  simp [stdBasis, EuclideanSpace.basisFun_apply, PiLp.inner_apply,
    EuclideanSpace.single_apply, Real.inner_apply]

private theorem G_stdBasis (i : Fin 5) : S4AmbientClifford.G (stdBasis i) =
    S4AmbientClifford.gam i := by
  simp [S4AmbientClifford.G, stdBasis, EuclideanSpace.basisFun_apply,
    EuclideanSpace.single_apply]

private theorem F5_stdBasis : F5 stdBasis = -(1 : M) := by
  rw [F5_value]
  simp only [G_stdBasis]
  exact S4AmbientClifford.gamma_clifford.2.2

private theorem frame_product (x : Fin 5 → E5)
    (hx : ∀ i j, ⟪x i, x j⟫_ℝ = if i = j then 1 else 0) :
    F5 x = -((stdBasis.det x) • (1 : M)) := by
  have hstd := Alt5_frame stdBasis stdBasis_orthonormal
  rw [F5_stdBasis] at hstd
  have hframe := Alt5_frame x hx
  have hexpand := congrArg (fun f : E5 [⋀^Fin 5]→ₗ[ℝ] M => f x) Alt5_basis_factor
  simp only [AlternatingMap.smulRight_apply] at hexpand
  rw [hstd] at hexpand
  have h120 : (120 : ℝ) ≠ 0 := by norm_num
  apply (smul_right_injective M h120)
  change (120 : ℝ) • F5 x = (120 : ℝ) • (-((stdBasis.det x) • (1 : M)))
  rw [← hframe, hexpand]
  simp [smul_smul, mul_comm]

private def outwardFrame (p : S4)
    (b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) p)) : Fin 5 → E5 :=
  Fin.cases (p : E5) (fun i => S4OutwardNativeOrientation.ambientColumn p (b i))

private theorem outwardFrame_orthonormal (p : S4)
    (b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) p))
    (hb : ∀ i j, S4StereographicMetric.roundInner p (b i) (b j) = if i = j then 1 else 0) :
    ∀ i j, ⟪outwardFrame p b i, outwardFrame p b j⟫_ℝ = if i = j then 1 else 0 := by
  intro i j
  have hn : ‖(p : E5)‖ = 1 := mem_sphere_zero_iff_norm.mp p.property
  have hs : ⟪(p : E5), (p : E5)⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hn]; norm_num
  have ht (i : Fin 4) := S4NativeClifford.native_clifford_contract.1 p (b i)
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · simpa [outwardFrame] using hs
  · have h0 : (0 : Fin 5) ≠ j.succ := Ne.symm (Fin.succ_ne_zero j)
    simpa [outwardFrame, h0] using ht j
  · simpa [outwardFrame, real_inner_comm] using ht i
  · simpa [outwardFrame, S4StereographicMetric.roundInner,
      S4OutwardNativeOrientation.ambientColumn] using hb i j

private theorem outwardFrame_det (p : S4)
    (b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) p))
    (ho : b.orientation = S4OutwardNativeOrientation.nativeOutwardOrientation p)
    (hb : ∀ i j, S4StereographicMetric.roundInner p (b i) (b j) = if i = j then 1 else 0) :
    stdBasis.det (outwardFrame p b) = 1 := by
  let X := S4OutwardNativeOrientation.outwardMatrix p b
  have hcol (i j : Fin 5) : X i j = outwardFrame p b j i := by
    refine Fin.cases ?_ (fun k => ?_) j <;> rfl
  have hX : stdBasis.toMatrix (outwardFrame p b) = X := by
    ext i j
    rw [hcol]
    simp [stdBasis, Basis.toMatrix_apply, EuclideanSpace.basisFun_repr]
  have horth : Xᵀ * X = 1 := by
    ext i j
    have h := outwardFrame_orthonormal p b hb i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
    simp_rw [hcol]
    simpa only [PiLp.inner_apply, Real.inner_apply, mul_comm] using h
  have hdet : Matrix.det X * Matrix.det X = 1 := by
    have h := congrArg Matrix.det horth
    simpa [Matrix.det_mul, Matrix.det_transpose] using h
  have hp : 0 < Matrix.det X :=
    (S4OutwardNativeOrientation.orientation_iff_outward_det_positive p b).1 ho
  rw [Basis.det_apply, hX]
  nlinarith

run_cmd do let err ← IO.getStderr; err.putStrLn "B99:FRAME:NOT_PASS"; err.flush

/-- The algebraic cancellation uses exactly the normal square and four
normal-tangent anticommutation relations. It assumes the ordered five-product
separately; it is not the outward-volume theorem. -/
private theorem four_products_of_five (n a b c d : M)
    (hn : n * n = 1)
    (ha : a * n = -(n * a)) (hb : b * n = -(n * b))
    (hc : c * n = -(n * c)) (hd : d * n = -(n * d))
    (hfive : n * a * b * c * d = -1) :
    -((n*a) * (n*b) * (n*c) * (n*d)) = n := by
  have hpair (x y : M) (hx : x * n = -(n * x)) :
      (n*x)*(n*y) = -(x*y) := by
    rw [mul_assoc, ← mul_assoc x n y, hx, neg_mul, mul_neg,
      ← mul_assoc n (n*x) y, ← mul_assoc n n x, hn, one_mul]
  have hfour : (n*a) * (n*b) * (n*c) * (n*d) = a*b*c*d := by
    calc
      (n*a) * (n*b) * (n*c) * (n*d) = ((n*a)*(n*b))*((n*c)*(n*d)) := by noncomm_ring
      _ = (-(a*b)) * (-(c*d)) := by rw [hpair a b ha, hpair c d hc]
      _ = a*b*c*d := by noncomm_ring
  rw [hfour]
  have h := congrArg (fun x : M => n * x) hfive
  simp only [mul_neg, mul_one] at h
  have hnprod : n * (n * a * b * c * d) = a*b*c*d := by
    calc
      n * (n * a * b * c * d) = (n*n) * a*b*c*d := by noncomm_ring
      _ = a*b*c*d := by rw [hn, one_mul]
  rw [hnprod] at h
  rw [h, neg_neg]

run_cmd do let err ← IO.getStderr; err.putStrLn "B99:ALGEBRA:NOT_PASS"; err.flush

/-- Original native outward-first chirality identity for every oriented
round-orthonormal tangent basis. -/
theorem native_outward_volume :
  ∀ (p : S4) (b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) p)),
    b.orientation = S4OutwardNativeOrientation.nativeOutwardOrientation p →
    (∀ i j : Fin 4, S4StereographicMetric.roundInner p (b i) (b j) = if i = j then 1 else 0) →
    -(S4NativeClifford.nativeClifford p (b 0) * S4NativeClifford.nativeClifford p (b 1) *
      S4NativeClifford.nativeClifford p (b 2) * S4NativeClifford.nativeClifford p (b 3)) =
      S4AmbientClifford.G (p : E5) := by
  intro p b ho hb
  let x := outwardFrame p b
  have hx := outwardFrame_orthonormal p b hb
  have hd := outwardFrame_det p b ho hb
  have hp := frame_product x hx
  rw [hd] at hp
  have hfive : S4AmbientClifford.G (p : E5) *
      S4AmbientClifford.G (S4OutwardNativeOrientation.ambientColumn p (b 0)) *
      S4AmbientClifford.G (S4OutwardNativeOrientation.ambientColumn p (b 1)) *
      S4AmbientClifford.G (S4OutwardNativeOrientation.ambientColumn p (b 2)) *
      S4AmbientClifford.G (S4OutwardNativeOrientation.ambientColumn p (b 3)) = -(1 : M) := by
    norm_num [x, outwardFrame, F5_value] at hp ⊢
    exact hp
  have hn : S4AmbientClifford.G (p : E5) * S4AmbientClifford.G (p : E5) = 1 :=
    (S4AmbientClifford.ambient_clifford.2.2 p).1
  have ha (i : Fin 4) :
      S4AmbientClifford.G (S4OutwardNativeOrientation.ambientColumn p (b i)) *
        S4AmbientClifford.G (p : E5) =
      -(S4AmbientClifford.G (p : E5) *
        S4AmbientClifford.G (S4OutwardNativeOrientation.ambientColumn p (b i))) := by
    have h := frame_anticomm x hx i.succ 0 (by simp)
    simpa [x, outwardFrame] using h
  simpa [S4NativeClifford.nativeClifford] using
    four_products_of_five (S4AmbientClifford.G (p : E5))
      (S4AmbientClifford.G (S4OutwardNativeOrientation.ambientColumn p (b 0)))
      (S4AmbientClifford.G (S4OutwardNativeOrientation.ambientColumn p (b 1)))
      (S4AmbientClifford.G (S4OutwardNativeOrientation.ambientColumn p (b 2)))
      (S4AmbientClifford.G (S4OutwardNativeOrientation.ambientColumn p (b 3)))
      hn (ha 0) (ha 1) (ha 2) (ha 3) hfive

run_cmd do let err ← IO.getStderr; err.putStrLn "B99:WHOLE:NOT_PASS"; err.flush
run_cmd do let err ← IO.getStderr; err.putStrLn "B99:BODY_COMPLETE:NOT_PASS"; err.flush

end OutwardVolume

run_cmd do let err ← IO.getStderr; err.putStrLn "B98_COMBINED:SOURCE_EOF:NOT_PASS"; err.flush

end KnotHolonomy.ProofExecution20261113.S4NativeClifford
