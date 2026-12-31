import Lean
import KnotHolonomy.ProofExecution20261113.OriginalSmoothBodyPathsHaveTheirActualNormalizedTransport
import KnotHolonomy.ProofExecution20261113.OriginalCompactBodyAffineAtomFirstJet
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport
import KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedHolonomyAtomHasItsActualBanachDerivative
import KnotHolonomy.ProofExecution20261113.OriginalSmoothAdjointCorrectionHasItsActualNativeCurvature

noncomputable section
open Set Filter Function Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle Matrix Matrix.Norms.Elementwise
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open BoundaryTransport ManifoldConnections GaugeGeometry
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open B2853NativeDeterminantFrame
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency.types false
open KnotHolonomy.Dots.Development.FlatCorrespondence
open OriginalSmoothBodyPathsHaveTheirActualNormalizedTransport
open OriginalCompactBodyAffineAtomFirstJet
open OriginalSignedNativeTransportDuhamel
open scoped unitInterval
open private restrictedFrame from KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction
open private smooth_smul from KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace
open private correctedSmoothSU2 from KnotHolonomy.ProofExecution20261113.OriginalSmoothAdjointCorrectionHasItsActualNativeCurvature
open private actualQuadraticError_gives_fderiv from KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedHolonomyAtomHasItsActualBanachDerivative
attribute [local instance] LieRing.ofAssociativeRing

namespace KnotHolonomy.ProofExecution20261113.OriginalCrossFramePathsHaveTheirSameActualPhysicalDuhamel
universe u
variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk ν omega)

def physicalLine (u₀ : ASDAdjoint.CovariantTensor S.bundle 1) :
    ASDAdjoint.CovariantTensor S.bundle 1 :=
  fun q => S.weight q • u₀ q

/-- Only the genuine connection and patchwise transports can inhabit this record.
No relation on inactive cut extensions is imposed. -/
structure NativeAffineTransport (A : ASDConfiguration.SmoothSU2Connection S.bundle)
    (u₀ : ASDAdjoint.CovariantTensor S.bundle 1) (Q : ℝ → PhysicalPoint S)
    (a : NativePatch S.bundle) where
  conn : ℝ → ASDConfiguration.SmoothSU2Connection S.bundle
  origin : conn 0 = A
  native : ∀ r : ℝ, (conn r).val.val =
    ASDAdjoint.addToConnection S.bundle A.val.val (r • physicalLine S u₀)
  P : ℝ → NativePatch S.bundle → ℝ → SU2
  start : ∀ r, P r a 0 = 1
  ode : ∀ r i t, t ∈ activeTime S.bundle Q i →
    HasDerivWithinAt (fun s => (P r i s : Matrix2))
      (-(coeff S.bundle (conn r) Q i t * (P r i t : Matrix2))) (activeTime S.bundle Q i) t
  overlap : ∀ r i j t, t ∈ activeTime S.bundle Q i → t ∈ activeTime S.bundle Q j →
    P r j t = actualNormTransitionGroup S.bundle i.center j.center (Q t) * P r i t
  unique : ∀ r (V : NativePatch S.bundle → ℝ → Matrix2), V a 0 = 1 →
    (∀ i t, t ∈ activeTime S.bundle Q i → V i t ∈ SU2 ∧
      HasDerivWithinAt (V i) (-(coeff S.bundle (conn r) Q i t * V i t)) (activeTime S.bundle Q i) t) →
    (∀ i j t, t ∈ activeTime S.bundle Q i → t ∈ activeTime S.bundle Q j →
      V j t = changeFrame S.bundle Q i j t * V i t) →
    ∀ i t, t ∈ activeTime S.bundle Q i → V i t = (P r i t : Matrix2)
  U : MatrixTimePath
  lie : ∀ t : I, U t ∈ su2
  insertion : ∀ i t, t ∈ activeTime S.bundle Q i →
    matrixTimeExtend U t = star (P 0 i t : Matrix2) *
      (coeff S.bundle (conn 1) Q i t - coeff S.bundle A Q i t) * (P 0 i t : Matrix2)

private theorem actualConnections (A : ASDConfiguration.SmoothSU2Connection S.bundle)
    (b : ASDAdjoint.CovariantTensor S.bundle 1) (hb : ActualSmoothPhysicalDirection S b) :
    ∃ C : ℝ → ASDConfiguration.SmoothSU2Connection S.bundle,
      C 0 = A ∧ ∀ r, (C r).val.val = ASDAdjoint.addToConnection S.bundle A.val.val (r • b) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  choose C hC using fun r : ℝ =>
    correctedSmoothSU2 S.bundle S.adjoint A (r • b)
      (smooth_smul S.bundle S.adjoint b hb r)
  refine ⟨C,?_,hC⟩
  apply Subtype.ext
  apply Subtype.ext
  have hzero : (0 : ℝ) • b = 0 := by
    funext q
    exact zero_smul ℝ (b q)
  rw [hC,hzero]
  apply CovariantDerivative.ext
  funext s q
  apply ContinuousLinearMap.ext
  intro v
  rw [ASDAdjoint.addToConnection_apply]
  change A.val.val s q v + (0 : S.bundle.Fiber q) = A.val.val s q v
  exact add_zero _

/-- Read the real physical insertion in the two normalized columns where
both cutoffs are one. This uses neither an atom nor a global frame. -/
private theorem rawColumn (A : ASDConfiguration.SmoothSU2Connection S.bundle)
    (b : ASDAdjoint.CovariantTensor S.bundle 1) (C : ℝ → ASDConfiguration.SmoothSU2Connection S.bundle)
    (hC : ∀ r, (C r).val.val = ASDAdjoint.addToConnection S.bundle A.val.val (r • b)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ (i : NativePatch S.bundle) (r : ℝ) (q : PhysicalPoint S) (v : TangentSpace (𝓡 4) q),
      q ∈ active S.bundle i →
      plateauMatrix S.bundle i.center i.outer i.inner (C r) q v =
        plateauMatrix S.bundle i.center i.outer i.inner A q v +
          r • nativeInsertedMatrix S i.center (fun _ => 1) (fun _ => 1) b q v := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro i r q v hq
  have hc := interior_subset hq.1.2
  change i.outer q = 1 at hc
  have hp := interior_subset hq.2
  change i.inner q = 1 at hp
  have ht (s : ASDConfiguration.Section S.bundle) :
      (C r).val.val s q v = A.val.val s q v +
        r • ASDAdjoint.AdjointFiber.toEnd (S.bundle.Fiber q) (b q (fun _ => v)) (s q) := by
    rw [hC, ASDAdjoint.addToConnection_apply]
    let L := ASDAdjoint.AdjointFiber.realEndInclusion (S.bundle.Fiber q)
    change _ + L (r • b q (fun _ => v)) (s q) = _ + r • L (b q (fun _ => v)) (s q)
    rw [map_smul,ContinuousLinearMap.smul_apply]
  let W : Matrix2 := fun k j => (restrictedFrame S.bundle i.center q
    (ASDAdjoint.AdjointFiber.toEnd (S.bundle.Fiber q) (b q (fun _ => v))
      (cutColumn S.bundle i.center i.outer j q))) k
  have ei : nativeInsertedMatrix S i.center (fun _ => 1) (fun _ => 1) b q v = W := by
    simp only [nativeInsertedMatrix, W, cutColumn, hc, one_smul]
  rw [ei]
  simp only [plateauMatrix, ContinuousLinearMap.smul_apply, hp, one_smul]
  ext k j
  change (restrictedFrame S.bundle i.center q
    ((C r).val.val (cutColumn S.bundle i.center i.outer j) q v)) k = _
  rw [ht]
  let U := (restrictedFrame S.bundle i.center q).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  let s := cutColumn S.bundle i.center i.outer j
  let w := ASDAdjoint.AdjointFiber.toEnd (S.bundle.Fiber q) (b q (fun _ => v)) (s q)
  change (U (A.val.val s q v + r • w)) k =
    (U (A.val.val s q v)) k + r • (U w) k
  rw [map_add,map_smul] <;> rfl

private theorem rU (g : SU2) : (g : Matrix2) * star (g : Matrix2) = 1 :=
  congrArg (fun x : SU2 => (x : Matrix2)) (mul_inv_cancel g)

private theorem lU (g : SU2) : star (g : Matrix2) * (g : Matrix2) = 1 :=
  congrArg (fun x : SU2 => (x : Matrix2)) (inv_mul_cancel g)

private theorem pullsLie (g : SU2) (J : Matrix2) (h : J ∈ su2) :
    star (g : Matrix2) * J * (g : Matrix2) ∈ su2 := by
  have hJ : star J = -J := h.1
  constructor
  · change star (star (g : Matrix2) * J * (g : Matrix2)) = _
    simp only [star_mul, star_star, hJ, neg_mul, mul_neg, mul_assoc]
  · rw [Matrix.trace_mul_comm, ← mul_assoc, rU, one_mul]
    exact h.2

private theorem pullsMatch (g p : SU2) (J K : Matrix2) (h : (g : Matrix2) * J = K * g) :
    star ((g * p : SU2) : Matrix2) * K * ((g * p : SU2) : Matrix2) =
      star (p : Matrix2) * J * (p : Matrix2) := by
  change star ((g : Matrix2) * p) * K * ((g : Matrix2) * p) = _
  rw [star_mul,mul_assoc _ K,← mul_assoc K,← h,← mul_assoc,← mul_assoc,
    mul_assoc (star (p : Matrix2)) (star (g : Matrix2)) (g : Matrix2), lU,mul_one]

private theorem coefficientChange (g i₀ i₁ j₀ j₁ : Matrix2)
    (h : g * i₁ - j₁ * g = g * i₀ - j₀ * g) :
    g * (i₁ - i₀) = (j₁ - j₀) * g := by
  rw [mul_sub,sub_mul]
  calc
    g * i₁ - g * i₀ = (g * i₁ - j₁ * g) - g * i₀ + j₁ * g := by abel
    _ = _ := by rw [h]; abel

/-- Glue by actual transition equalities, without choosing a subdivision or a global frame. -/
private theorem gluedInsertion {ι : Type*} (T : ι → Set ℝ)
    (hopen : ∀ i t, t ∈ T i → T i ∈ 𝓝[Icc (0:ℝ) 1] t)
    (hcover : ∀ t ∈ Icc (0:ℝ) 1, ∃ i, t ∈ T i)
    (P : ι → ℝ → SU2) (J : ι → ℝ → Matrix2)
    (hP : ∀ i t, t ∈ T i →
      ∃ d, HasDerivWithinAt (fun s => (P i s : Matrix2)) d (T i) t)
    (hJ : ∀ i, Continuous (J i)) (hlie : ∀ i t, J i t ∈ su2)
    (hmatch : ∀ i j t, t ∈ T i → t ∈ T j →
      star (P j t : Matrix2) * J j t * (P j t : Matrix2) =
        star (P i t : Matrix2) * J i t * (P i t : Matrix2))
    (hsub : ∀ i, T i ⊆ Icc (0:ℝ) 1) :
    ∃ U : MatrixTimePath, (∀ t, U t ∈ su2) ∧ ∀ i t, t ∈ T i →
      matrixTimeExtend U t = star (P i t : Matrix2) * J i t * (P i t : Matrix2) := by
  classical
  let F (i : ι) (t : ℝ) := star (P i t : Matrix2) * J i t * (P i t : Matrix2)
  let v (t : ℝ) := if ht : t ∈ Icc (0:ℝ) 1 then F (hcover t ht).choose t else 0
  have he (i : ι) (t : ℝ) (ht : t ∈ T i) : v t = F i t := by
    rw [show v t = F (hcover t (hsub i ht)).choose t by simp only [v,dif_pos (hsub i ht)]]
    exact hmatch i _ t ht (hcover t (hsub i ht)).choose_spec
  have hc : ContinuousOn v (Icc (0:ℝ) 1) := by
    intro t ht
    obtain ⟨i,hi⟩ := hcover t ht
    obtain ⟨d,hd⟩ := hP i t hi
    have hs : ContinuousWithinAt (fun s => star (P i s : Matrix2)) (T i) t :=
      (matrix_hasDerivWithinAt_conjTranspose hd).continuousWithinAt
    have hm : ContinuousWithinAt (fun s => star (P i s : Matrix2) * J i s) (T i) t :=
      (matrixLeftMultiplication.continuous.continuousAt.comp_continuousWithinAt hs).clm_apply
        (hJ i).continuousWithinAt
    have hf : ContinuousWithinAt (F i) (T i) t :=
      (matrixLeftMultiplication.continuous.continuousAt.comp_continuousWithinAt hm).clm_apply hd.continuousWithinAt
    have hv : ContinuousWithinAt v (T i) t :=
      hf.congr (fun s h => he i s h) (he i t hi)
    exact hv.mono_of_mem_nhdsWithin (hopen i t hi)
  let U : MatrixTimePath := ⟨fun t => v t,continuousOn_iff_continuous_restrict.mp hc⟩
  refine ⟨U,?_,?_⟩
  · intro t
    obtain ⟨i,hi⟩ := hcover t t.property
    change v t ∈ su2
    rw [he i t hi]
    exact pullsLie (P i t) (J i t) (hlie i t)
  · intro i t ht
    exact (matrixTimeExtend_coe U ⟨t,hsub i ht⟩).trans (he i t ht)

def ExpectedActualCrossFrameInsertionB3060 : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ (A : ASDConfiguration.SmoothSU2Connection S.bundle)
      (u₀ : ASDAdjoint.CovariantTensor S.bundle 1),
    let uPhys : ASDAdjoint.CovariantTensor S.bundle 1 := fun q => S.weight q • u₀ q
    ActualSmoothPhysicalDirection S uPhys →
    ∀ (Q : ℝ → PhysicalPoint S), ContMDiff 𝓘(ℝ,ℝ) (𝓡 4) ∞ Q →
    ∀ a : NativePatch S.bundle, Q 0 ∈ active S.bundle a →
      ∃ L : NativeAffineTransport S A u₀ Q a,
        (∀ r, (L.conn r).val.val = ASDAdjoint.addToConnection S.bundle A.val.val (r • uPhys)) ∧
        (∀ i t, t ∈ activeTime S.bundle Q i →
          let J := coeff S.bundle (L.conn 1) Q i t - coeff S.bundle A Q i t
          J = nativeInsertedMatrix S i.center (fun _ => 1) (fun _ => 1) uPhys
            (Q t) (realCurveTangent (𝓡 4) Q t) ∧
          (∀ r, coeff S.bundle (L.conn r) Q i t = coeff S.bundle A Q i t + r • J) ∧
          matrixTimeExtend L.U t = star (L.P 0 i t : Matrix2) * J * (L.P 0 i t : Matrix2)) ∧
        ∀ i j t, t ∈ activeTime S.bundle Q i → t ∈ activeTime S.bundle Q j →
          changeFrame S.bundle Q i j t *
              (coeff S.bundle (L.conn 1) Q i t - coeff S.bundle A Q i t) =
            (coeff S.bundle (L.conn 1) Q j t - coeff S.bundle A Q j t) *
              changeFrame S.bundle Q i j t

theorem the_same_physical_variation_supplies_the_original_cross_frame_insertion :
    ExpectedActualCrossFrameInsertionB3060.{u} := by
  intro K disk ν omega S
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro A u₀ uPhys hu Q hQ a ha
  obtain ⟨C,h0,hC⟩ := actualConnections S A uPhys hu
  let J (i : NativePatch S.bundle) (t : ℝ) :=
    coeff S.bundle (C 1) Q i t - coeff S.bundle A Q i t
  have hStep (i : NativePatch S.bundle) (t : ℝ) (hi : t ∈ activeTime S.bundle Q i) (r : ℝ) :
      coeff S.bundle (C r) Q i t = coeff S.bundle A Q i t +
        r • nativeInsertedMatrix S i.center (fun _ => 1) (fun _ => 1) uPhys
          (Q t) (realCurveTangent (𝓡 4) Q t) :=
    rawColumn S A uPhys C hC i r (Q t) _ hi.2
  have hJ (i : NativePatch S.bundle) (t : ℝ) (hi : t ∈ activeTime S.bundle Q i) :
      J i t = nativeInsertedMatrix S i.center (fun _ => 1) (fun _ => 1) uPhys
        (Q t) (realCurveTangent (𝓡 4) Q t) := by
    unfold J
    rw [hStep i t hi 1,one_smul,add_sub_cancel_left]
  obtain ⟨cov,hA,_,hdA,_⟩ :=
    the_original_smooth_path_has_its_actual_normalized_transition_equation S.bundle A Q hQ
  obtain ⟨_,hB,_,hdB,_⟩ :=
    the_original_smooth_path_has_its_actual_normalized_transition_equation S.bundle (C 1) Q hQ
  have hov (i j : NativePatch S.bundle) (t : ℝ) (hi : t ∈ activeTime S.bundle Q i)
      (hj : t ∈ activeTime S.bundle Q j) :
      changeFrame S.bundle Q i j t * J i t = J j t * changeFrame S.bundle Q i j t :=
    coefficientChange _ _ _ _ _ ((hdB i j t hi.2 hj.2).unique (hdA i j t hi.2 hj.2))
  choose P hp using fun r =>
    (the_same_unrestricted_path_has_its_unique_actual_atlas_transport S.bundle (C r) Q hQ).2 a ha
  have hOpen (i : NativePatch S.bundle) (t : ℝ) (ht : t ∈ activeTime S.bundle Q i) :
      activeTime S.bundle Q i ∈ 𝓝[Icc (0:ℝ) 1] t := by
    have hh : Q ⁻¹' active S.bundle i ∈ 𝓝 t :=
      ((hA i).1.preimage hQ.continuous).mem_nhds ht.2
    exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hh)
  have hMatch (i j : NativePatch S.bundle) (t : ℝ) (hi : t ∈ activeTime S.bundle Q i)
      (hj : t ∈ activeTime S.bundle Q j) :
      star (P 0 j t : Matrix2) * J j t * (P 0 j t : Matrix2) =
        star (P 0 i t : Matrix2) * J i t * (P 0 i t : Matrix2) := by
    rw [(hp 0).2.2.1 i j t hi hj]
    exact pullsMatch _ _ _ _ (hov i j t hi hj)
  obtain ⟨U,hLie,hU⟩ := gluedInsertion (activeTime S.bundle Q) hOpen
    (fun t ht => (cov (Q t)).imp fun i hi => ⟨ht,hi⟩) (P 0) J
    (fun i t ht => ⟨_,(hp 0).2.1 i t ht⟩)
    (fun i => (hB i).2.1.continuous.sub (hA i).2.1.continuous)
    (fun i t => su2.sub_mem ((hB i).2.2 t) ((hA i).2.2 t)) hMatch
    (fun i _ ht => ht.1)
  let L : NativeAffineTransport S A u₀ Q a :=
    ⟨C,h0,hC,P,fun r => (hp r).1,fun r => (hp r).2.1,fun r => (hp r).2.2.1,
      fun r => (hp r).2.2.2,U,hLie,hU⟩
  refine ⟨L,hC,?_,hov⟩
  intro i t ht J₀
  refine ⟨hJ i t ht,?_,hU i t ht⟩
  intro r
  change coeff S.bundle (C r) Q i t = coeff S.bundle A Q i t + r • J i t
  rw [hJ i t ht]
  exact hStep i t ht r

private theorem zeroTransport (B : MatrixTimePath) (hB : ∀ t, B t ∈ su2) (h : B = 0) (t : I) :
    nonflatMatrixTransport B hB t = 1 := by
  subst B
  have hw (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      HasDerivWithinAt (fun _ : ℝ => (1 : Matrix2))
        (-(matrixTimeExtend (0 : MatrixTimePath) s * 1)) (Icc (0:ℝ) 1) s := by
    have hz : matrixTimeExtend (0 : MatrixTimePath) s = 0 := rfl
    rw [hz,zero_mul,neg_zero]
    exact (hasDerivAt_const s (1 : Matrix2)).hasDerivWithinAt
  exact (nonflatMatrixTransport_unique 0 hB (fun _ => 1) rfl hw t.property).symm

private theorem zeroJet (B : MatrixTimePath) (hB : ∀ t, B t ∈ su2) (h : B = 0)
    (U : MatrixTimePath) :
    actualSignedEndpointDuhamel B hB U = -(∫ s in (0:ℝ)..1, matrixTimeExtend U s) := by
  have he : actualOrderedInsertion (actualCompactTransportAdjoint B hB)
      (actualCompactTransport B hB) U = U := by
    apply ContinuousMap.ext
    intro t
    rw [actualOrderedInsertion_apply]
    change (nonflatMatrixTransport B hB (t:ℝ))ᴴ * U t * nonflatMatrixTransport B hB (t:ℝ) = U t
    rw [zeroTransport B hB h t,Matrix.conjTranspose_one,one_mul,mul_one]
  have ht : actualCompactTransport B hB (1:I) = 1 := zeroTransport B hB h 1
  rw [actualSignedEndpointDuhamel_apply,he,ht,one_mul,matrixTimePrimitive_apply]
  rfl

private theorem relativeJet (U : MatrixTimePath) (h : ∀ t, U t ∈ su2) :
    HasDerivAt
      (fun r : ℝ => nonflatMatrixTransport (r • U) (fun t => su2.smul_mem r (h t)) 1)
      (-(∫ s in (0:ℝ)..1, matrixTimeExtend U s)) 0 := by
  let K : ℝ → MatrixTimePath := fun r => r • U
  let hK : ∀ r t, K r t ∈ su2 := fun r t => su2.smul_mem r (h t)
  let T (r : ℝ) : Matrix2 := nonflatMatrixHolonomy (K r) (hK r)
  let D := actualSignedEndpointDuhamel (K 0) (hK 0) U
  let L := (ContinuousLinearMap.id ℝ ℝ).smulRight D
  let C := 64 * ‖U‖ ^ (2:ℕ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hk : K 0 = 0 := zero_smul ℝ U
  have hE (r : ℝ) : ‖T (0+r) - T 0 - L r‖ ≤ C * ‖r‖^2 := by
    rw [zero_add]
    exact B2863ActualAffineCompactEndpoint.signed_endpoint_of_the_actual_affine_time_path
      K hK U r (by rw [hk,zero_add])
  have hd := (actualQuadraticError_gives_fderiv T 0 L C hC hE).hasDerivAt
  change HasDerivAt T ((1 : ℝ) • D) 0 at hd
  rw [one_smul] at hd
  exact hd.congr_deriv (zeroJet (K 0) (hK 0) hk U)

private theorem productODE (A J P T : Matrix2) (r : ℝ)
    (h : P * star P = 1) :
    -(A * P) * T + P * (-((r • (star P * J * P)) * T)) =
      -((A + r • J) * (P * T)) := by
  rw [neg_mul,mul_neg,smul_mul_assoc,mul_smul_comm,
    ← mul_assoc P _ T,← mul_assoc P _ P,← mul_assoc P _ J,h,one_mul,
    add_mul,smul_mul_assoc,mul_assoc,mul_assoc,neg_add]

def ExpectedSignedPhysicalDuhamelB3060 : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ (A : ASDConfiguration.SmoothSU2Connection S.bundle)
      (u₀ : ASDAdjoint.CovariantTensor S.bundle 1),
    let uPhys : ASDAdjoint.CovariantTensor S.bundle 1 := fun q => S.weight q • u₀ q
    ActualSmoothPhysicalDirection S uPhys →
    ∀ (Q : ℝ → PhysicalPoint S), ContMDiff 𝓘(ℝ,ℝ) (𝓡 4) ∞ Q →
    ∀ a : NativePatch S.bundle, Q 0 ∈ active S.bundle a →
      ∃ L : NativeAffineTransport S A u₀ Q a,
        (∀ (r : ℝ) i t, t ∈ activeTime S.bundle Q i →
          (L.P r i t : Matrix2) =
            (L.P 0 i t : Matrix2) *
              nonflatMatrixTransport (r • L.U) (fun s => su2.smul_mem r (L.lie s)) t) ∧
        ∀ b : NativePatch S.bundle, Q 1 ∈ active S.bundle b →
          let H₀ := (L.P 0 b 1 : Matrix2)
          let R := ∫ s in (0 : ℝ)..1, matrixTimeExtend L.U s
          let D := -(H₀ * R)
          HasDerivAt (fun r => (L.P r b 1 : Matrix2)) D 0 ∧
          HasDerivAt (fun r => (L.P r b 1 : Matrix2) * star H₀) (D * star H₀) 0 ∧
          D * star H₀ = -(H₀ * R * star H₀)

theorem the_original_cross_frame_endpoints_have_the_same_signed_duhamel_derivative :
    ExpectedSignedPhysicalDuhamelB3060.{u} := by
  intro K disk ν omega S
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro A u₀ uPhys hu Q hQ a ha
  obtain ⟨L,_,hrow,_⟩ := the_same_physical_variation_supplies_the_original_cross_frame_insertion S A u₀ hu Q hQ a ha
  let T (r : ℝ) := nonflatMatrixTransport (r • L.U) (fun s => su2.smul_mem r (L.lie s))
  have he (r : ℝ) (i : NativePatch S.bundle) (t : ℝ) (ht : t ∈ activeTime S.bundle Q i) :
      (L.P r i t : Matrix2) = (L.P 0 i t : Matrix2) * T r t := by
    let V := fun j s => (L.P 0 j s : Matrix2) * T r s
    symm
    refine L.unique r V ?_ ?_ ?_ i t ht
    · simp only [V,L.start,T,nonflatMatrixTransport_initial,mul_one]
      rfl
    · intro j s hs
      have hT : T r s ∈ SU2 := nonflatMatrixTransport_mem_SU2 _ _ hs.1
      refine ⟨SU2.mul_mem (L.P 0 j s).property hT,?_⟩
      have hp := L.ode 0 j s hs
      rw [L.origin] at hp
      have hv := (nonflatMatrixTransport_hasDerivWithinAt (r • L.U)
        (fun z => su2.smul_mem r (L.lie z)) hs.1).mono
        (show activeTime S.bundle Q j ⊆ Icc (0:ℝ) 1 from fun _ hk => hk.1)
      have ht' : matrixTimeExtend (r • L.U) s = r • matrixTimeExtend L.U s := rfl
      rw [ht',(hrow j s hs).2.2] at hv
      apply (matrix_hasDerivWithinAt_mul hp hv).congr_deriv
      rw [(hrow j s hs).2.1 r]
      exact productODE _ _ _ _ r (rU _)
    · intro j k s hj hk
      unfold V
      rw [L.overlap 0 j k s hj hk]
      change (changeFrame S.bundle Q j k s * (L.P 0 j s : Matrix2)) * T r s = _
      exact mul_assoc _ _ _
  refine ⟨L,he,?_⟩
  intro b hb H₀ R D
  have hbe (r : ℝ) : (L.P r b 1 : Matrix2) = H₀ * T r 1 :=
    he r b 1 ⟨by norm_num,hb⟩
  have hd : HasDerivAt (fun r => (L.P r b 1 : Matrix2)) D 0 := by
    have hh := (matrixLeftMultiplication H₀).hasFDerivAt.comp_hasDerivAt 0 (relativeJet L.U L.lie)
    have hz : matrixLeftMultiplication H₀ (-R) = D := mul_neg _ _
    exact ((hh.congr_deriv hz).congr_of_eventuallyEq (Eventually.of_forall hbe))
  refine ⟨hd,?_,neg_mul _ _⟩
  exact (matrixLeftMultiplication.flip (star H₀)).hasFDerivAt.comp_hasDerivAt 0 hd

#print axioms the_same_physical_variation_supplies_the_original_cross_frame_insertion
#print axioms the_original_cross_frame_endpoints_have_the_same_signed_duhamel_derivative

end KnotHolonomy.ProofExecution20261113.OriginalCrossFramePathsHaveTheirSameActualPhysicalDuhamel
