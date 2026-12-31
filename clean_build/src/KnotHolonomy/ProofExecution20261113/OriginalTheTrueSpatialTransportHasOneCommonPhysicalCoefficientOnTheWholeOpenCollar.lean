import KnotHolonomy.ProofExecution20261113.OriginalOnTheTwoOpenEndsAllNormalizedFramesShareOneTrueConnectionMatrix
import KnotHolonomy.ProofExecution20261113.OriginalTheSpatialConnectionInTheEndFrameIsTheExactDerivativeChangeOfTheNormalizedColumns

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module Matrix
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalNativeCompactInteriorHolonomyEnergy B2853PhysicalInteriorBudget
open B2853NativeDeterminantFrame B2853ActualPhysicalSelfDualAtom
open scoped _root_.Topology ContDiff Manifold Bundle BigOperators NNReal ENNReal Pointwise InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
open KnotHolonomy.Dots.Development.BoundaryTransport
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open private restrictedFrame from KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction

open KnotHolonomy.FullContracts20261013.CobordismPerturbations (ConnectionCore coreConnection)
open B2853ActualLoopImageCutoffs
open private complementFrameDomain complementFrameDomain_open from
  KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction

open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.FullContracts20261013.CobordismPerturbations (EndRestrictionOutput EndRestrictionRelation)
open private endUnitary endUnitary_apply endSlice end_slice_smooth end_slice_derivative sliceParameter
  slice_off_axis slice_parameter_smooth from
  KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedCoreHasItsActualEndRestrictions
open private boundary_inclusion_derivative_is_invertible from
  KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
open private endPointExt endPointExt_eq endOffAxis_open endPointExt_smooth from
  KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedReferenceHasItsActualSpatialEndCurvature
open private originalFiberSmooth from KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction
set_option synthInstance.maxHeartbeats 1900000
set_option maxRecDepth 58000
set_option maxHeartbeats 97000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency.types false
open OriginalTheSpatialConnectionInTheEndFrameIsTheExactDerivativeChangeOfTheNormalizedColumns

open OriginalOnTheTwoOpenEndsAllNormalizedFramesShareOneTrueConnectionMatrix
set_option maxHeartbeats 540000000
set_option maxRecDepth 104000
set_option synthInstance.maxHeartbeats 4200000
set_option synthInstance.maxSize 6000

namespace KnotHolonomy.ProofExecution20261113.OriginalTheTrueSpatialTransportHasOneCommonPhysicalCoefficientOnTheWholeOpenCollar

universe u

open KnotHolonomy.Dots.Development.FlatCorrespondence

private theorem continuous_read (T L F : ℝ → Matrix2) (t : ℝ)
    (ht : ContDiffAt ℝ ∞ T t) (hl : ContinuousAt L t)
    (he : F =ᶠ[𝓝 t] (fun s => (T s * L s - deriv T s) * star (T s))) :
    ContinuousAt F t := by
  have hd : ContinuousAt (deriv T) t := by
    have h : ContinuousAt (fun s => fderiv ℝ T s 1) t :=
      (ht.continuousAt_fderiv (by simp)).clm_apply continuousAt_const
    simpa only [fderiv_apply_one_eq_deriv] using h
  exact (((ht.continuousAt.mul hl).sub hd).mul ht.continuousAt.star).congr he.symm

private theorem lie_read (T : ℝ → Matrix2) (t : ℝ) (L dT : Matrix2)
    (hu : ∀ s, T s ∈ SU2) (hl : L ∈ su2) (hd : HasDerivAt T dT t) :
    (T t * L - dT) * star (T t) ∈ su2 := by
  let g : ℝ → SU2 := fun s => ⟨T s,hu s⟩
  rw [sub_mul]
  let : LieRing Matrix2 := LieRing.ofAssociativeRing
  exact su2.sub_mem (su2_conjugation_mem (g t) hl) (su2_curve_logDerivative_mem g hd)

private theorem transport_read (B : ℝ → Matrix2) (hc : Continuous B) (hm : ∀ t, B t ∈ su2) :
    let J := Icc (0 : ℝ) 1
    ∃ V : ℝ → Matrix2, V 0 = 1 ∧
      (∀ t ∈ J, V t ∈ SU2 ∧ HasDerivWithinAt V (-(B t * V t)) J t) ∧
      ∀ W : ℝ → Matrix2, W 0 = 1 →
        (∀ t ∈ J, HasDerivWithinAt W (-(B t * W t)) J t) → ∀ t ∈ J, V t = W t := by
  intro J
  let b : MatrixTimePath := ⟨fun t => B t, hc.comp continuous_subtype_val⟩
  have hb : ∀ t, b t ∈ su2 := fun t => hm t
  have he (t : ℝ) (ht : t ∈ J) : matrixTimeExtend b t = B t :=
    matrixTimeExtend_coe b ⟨t,ht⟩
  refine ⟨nonflatMatrixTransport b hb, nonflatMatrixTransport_initial _ _, ?_, ?_⟩
  · intro t ht
    refine ⟨nonflatMatrixTransport_mem_SU2 b hb ht, ?_⟩
    rw [← he t ht]
    exact nonflatMatrixTransport_hasDerivWithinAt b hb ht
  · intro W hw hd t ht
    symm
    refine nonflatMatrixTransport_unique b hb W hw ?_ ht
    intro s hs
    rw [he s hs]
    exact hd s hs

theorem a_single_actual_connection_reading_on_both_sides_of_the_cutoff_gives_the_required_original_transport :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (side : Bool),
    letI := S.completion.ambientT2
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let E := S.bundle
    let Z := Complement (ASDGeometry.endKnot (K := Knot) side)
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let U := {p : P S | ∃ r : Completion.PositiveTime, ∃ x : Z, p = endSlice S.completion side r x}
    let cut := fun (a : P S) (χ : P S → ℝ) (p : P S) =>
      p ∈ complementFrameDomain E a ∧
      (∀ j, ASDConfiguration.SmoothSection E (cutColumn E a χ j)) ∧
      χ =ᶠ[𝓝 p] (fun _ => 1)
    ∃ (D : P S → P S → Matrix2)
      (C : ASDConfiguration.SmoothSU2Connection E → ∀ p : P S, TangentSpace (𝓡 4) p → Matrix2),
      (∀ p : P S, ∃ (a : P S) (χ : P S → ℝ), cut a χ p) ∧
      (∀ p ∈ U, ∀ a, D a p ∈ SU2 ∧
        (∀ w, op (D a p) (restrictedFrame E a p w) = ASDReference.endCoefficient E side p w) ∧
        (p ∈ complementFrameDomain E a → ContMDiffAt (𝓡 4) 𝓘(ℝ, Matrix2) ∞ (D a) p)) ∧
      (∀ p ∈ U, ∀ a χ, cut a χ p →
        ∀ (A : ASDConfiguration.SmoothSU2Connection E) (v : TangentSpace (𝓡 4) p),
          C A p v = (D a p * cutColumnMatrix E a χ A p v -
            mvfderiv (𝓡 4) (D a) p v) * star (D a p)) ∧
      (∀ A, ∀ p ∈ U, ∀ (a : ℝ) v, C A p (a • v) = a • C A p v) ∧
      ∀ (r : Completion.PositiveTime) (β : ℝ → Z),
        ContMDiff 𝓘(ℝ,ℝ) (𝓡 3) ∞ β →
        let γ := endSlice S.completion side r ∘ β
        let I₀ := Icc (0 : ℝ) 1
        ContMDiff 𝓘(ℝ,ℝ) (𝓡 4) ∞ γ ∧
        ∀ A : ASDConfiguration.SmoothSU2Connection E,
        let B := fun t => C A (γ t) (realCurveTangent (𝓡 4) γ t)
        Continuous B ∧ (∀ t, B t ∈ su2) ∧
        ∃ V : ℝ → Matrix2, V 0 = 1 ∧
          (∀ t ∈ I₀, V t ∈ SU2 ∧ HasDerivWithinAt V (-(B t * V t)) I₀ t) ∧
          ∀ (hr : 1 < r.val) (R : EndRestrictionOutput S A.val.val),
            let Y := fun t => (R.connection side r hr).val (β t) (realCurveTangent (𝓡 3) β t)
            (∀ t, B t = Y t) ∧
            ∀ W : ℝ → Matrix2, W 0 = 1 →
              (∀ t ∈ I₀, HasDerivWithinAt W (-(Y t * W t)) I₀ t) → ∀ t ∈ I₀, V t = W t := by
  intro Knot disk ν omega S side
  let := S.completion.ambientT2
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  intro E Z op U cut
  obtain ⟨D,C,hcut,hD,hC⟩ :=
    the_actual_end_frame_has_one_matrix_on_every_velocity_independent_of_the_cut_normalized_columns S side
  refine ⟨D,C,hcut,hD,hC,?_,?_⟩
  · intro A p hp c v
    obtain ⟨a,χ,ha⟩ := hcut p
    rw [hC p hp a χ ha A (c • v), hC p hp a χ ha A v,
      map_smul, map_smul, mul_smul_comm, ← smul_sub, smul_mul_assoc]
  intro r β hβ γ I₀
  have hγ : ContMDiff 𝓘(ℝ,ℝ) (𝓡 4) ∞ γ :=
    (end_slice_smooth S.completion side r).comp hβ
  have hu (s : ℝ) : γ s ∈ U := ⟨r,β s,rfl⟩
  have hder (a : P S) (t : ℝ) (ha : γ t ∈ complementFrameDomain E a) :
      HasDerivAt (fun s => D a (γ s))
        (mvfderiv (𝓡 4) (D a) (γ t) (realCurveTangent (𝓡 4) γ t)) t :=
    matrixAlongCurve_hasDerivAt (𝓡 4) (D a) γ
      (((hD _ (hu t) a).2.2 ha).mdifferentiableAt (by simp))
      (hγ.mdifferentiableAt (by simp))
  refine ⟨hγ,?_⟩
  intro A B
  have hlocal (t : ℝ) : ContinuousAt B t ∧ B t ∈ su2 := by
    obtain ⟨a,χ,ha,hs,hχ⟩ := hcut (γ t)
    let T := fun s => D a (γ s)
    let L := fun s => cutColumnMatrix E a χ A (γ s) (realCurveTangent (𝓡 4) γ s)
    constructor
    · have hT : ContDiffAt ℝ ∞ T t := contMDiffAt_iff_contDiffAt.mp
        (((hD _ (hu t) a).2.2 ha).comp t (hγ t))
      have hL : ContinuousAt L t := by
        have hone : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ).tangent ∞
            (fun s : ℝ => (⟨s,(NormedSpace.fromTangentSpace (𝕜 := ℝ) s).symm 1⟩ :
              TangentBundle 𝓘(ℝ,ℝ) ℝ)) :=
          contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
        have hlift := (hγ.contMDiff_tangentMap (m := ∞) (by simp)).comp hone
        let z : TangentBundle (𝓡 4) (P S) := ⟨γ t,realCurveTangent (𝓡 4) γ t⟩
        have ho : IsOpen ((Bundle.TotalSpace.proj : TangentBundle (𝓡 4) (P S) → P S) ⁻¹'
            complementFrameDomain E a) :=
          (complementFrameDomain_open E a).preimage (FiberBundle.continuous_proj _ _)
        have hz : z ∈ (Bundle.TotalSpace.proj : TangentBundle (𝓡 4) (P S) → P S) ⁻¹'
            complementFrameDomain E a := ha
        have h := ((originalCutColumnMatrix_smoothOn E a χ A hs) z hz).contMDiffAt
          (ho.mem_nhds hz)
        exact (h.comp t (hlift t)).continuousAt
      apply continuous_read T L B t hT hL
      have hint : γ t ∈ interior {p | χ p = 1} := mem_interior_iff_mem_nhds.mpr hχ
      have hnear : ∀ᶠ s in 𝓝 t, γ s ∈ complementFrameDomain E a ∩ interior {p | χ p = 1} :=
        (hγ t).continuousAt.eventually
          (((complementFrameDomain_open E a).inter isOpen_interior).mem_nhds ⟨ha,hint⟩)
      filter_upwards [hnear] with s hs'
      have hχ' : χ =ᶠ[𝓝 (γ s)] (fun _ => 1) := mem_interior_iff_mem_nhds.mp hs'.2
      have hd : deriv T s = _ := (hder a s hs'.1).deriv
      rw [hd]
      exact hC _ (hu s) a χ ⟨hs'.1,hs,hχ'⟩ A _
    · unfold B
      rw [hC _ (hu t) a χ ⟨ha,hs,hχ⟩ A]
      exact lie_read T t (L t) _ (fun s => (hD _ (hu s) a).1)
        (the_actual_cut_column_matrix_is_su2_on_its_normalized_plateau E a χ A hs _ _ hχ)
        (hder a t ha)
  have hc := continuous_iff_continuousAt.mpr (fun t => (hlocal t).1)
  have hm := fun t => (hlocal t).2
  obtain ⟨V,h0,hV,huniq⟩ := transport_read B hc hm
  refine ⟨hc,hm,V,h0,hV,?_⟩
  intro hr R Y
  have he (t : ℝ) : B t = Y t := by
    obtain ⟨a,χ,ha,hs,hχ⟩ := hcut (γ t)
    obtain ⟨F,dF,_,hread,hd,hrow⟩ :=
      the_actual_spatial_restriction_and_the_normalized_core_columns_differ_by_one_unitary_derivative
        S side r hr a χ β t hs hχ (hβ t)
    have hf : F = fun s => D a (γ s) := by
      funext s
      apply op.injective
      apply ContinuousLinearMap.ext
      intro w
      obtain ⟨v,rfl⟩ := (restrictedFrame E a (γ s)).surjective w
      exact (hread s v).trans ((hD _ (hu s) a).2.1 v).symm
    rw [hf] at hd
    have hd' := hd.unique (hder a t ha)
    have h := hrow A R
    rw [hf, hd'] at h
    exact (hC _ (hu t) a χ ⟨ha,hs,hχ⟩ A _).trans h.symm
  refine ⟨he,?_⟩
  intro W hw hd
  apply huniq W hw
  intro t ht
  rw [he t]
  exact hd t ht

end KnotHolonomy.ProofExecution20261113.OriginalTheTrueSpatialTransportHasOneCommonPhysicalCoefficientOnTheWholeOpenCollar
