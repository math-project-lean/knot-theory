import KnotHolonomy.ProofExecution20261113.OriginalPhysicalSignedAtomTubeHasItsPriorTwoVelocityComparison
import KnotHolonomy.ProofExecution20261113.OriginalTheTrueSpatialTransportHasOneCommonPhysicalCoefficientOnTheWholeOpenCollar

import KnotHolonomy.ProofExecution20261113.OriginalUnclockedAtomHasItsActualEndFrameCoefficient
import KnotHolonomy.ProofExecution20261113.OriginalNormalizedEndGermReadsItsNativeCartanCurvature

noncomputable section

open Set Filter Function Manifold Bundle Matrix ContinuousLinearMap
open scoped Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.Family.KnotComplement (Complement)
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalPhysicalSignedAtomTubeHasItsPriorTwoVelocityComparison
open OriginalTheTrueSpatialTransportHasOneCommonPhysicalCoefficientOnTheWholeOpenCollar
open OriginalUnclockedAtomHasItsActualEndFrameCoefficient
open OriginalNormalizedEndGermReadsItsNativeCartanCurvature
open B2853NativeDeterminantFrame
open KnotHolonomy.FullContracts20261013.CobordismPerturbations (EndRestrictionOutput)

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing
open private restrictedFrame complementFrameDomain complementFrameDomain_open from
  KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction
open private endSlice sliceParameter from
  KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedCoreHasItsActualEndRestrictions

open private endOffAxis_iff from
  KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedReferenceHasItsActualSpatialEndCurvature

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 95000000
set_option maxRecDepth 32000
set_option synthInstance.maxSize 6000
set_option synthInstance.maxHeartbeats 2200000

namespace KnotHolonomy.ProofExecution20261113.OriginalUnclockedEndTubeHasItsGeometricCartanCurvature

universe u

private abbrev endMatrixOp : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) :=
  Matrix.toEuclideanCLM

private theorem matrix_eq_of_restricted_reads
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega) (e : Bool) (a p : NativeP S)
    (M N : Matrix2)
    (hM : ∀ s, endMatrixOp M (restrictedFrame S.bundle a p s) =
      ASDReference.endCoefficient S.bundle e p s)
    (hN : ∀ s, endMatrixOp N (restrictedFrame S.bundle a p s) =
      ASDReference.endCoefficient S.bundle e p s) : M = N := by
  apply endMatrixOp.injective
  apply ContinuousLinearMap.ext
  intro w
  obtain ⟨s, rfl⟩ := (restrictedFrame S.bundle a p).surjective w
  exact (hM s).trans (hN s).symm

-- Reindex the base of a fiber action before introducing its fiber vector.
private def FrameReads {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega) (e : Bool) (a p : NativeP S) (M : Matrix2) : Prop :=
  ∀ s, endMatrixOp M (restrictedFrame S.bundle a p s) =
    ASDReference.endCoefficient S.bundle e p s

private def CurvatureReads {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega) (e : Bool) (F : ASDClosedGraph.TwoForm S.bundle)
    (p : NativeP S) (v w : Model 4) (M : Matrix2) : Prop :=
  ∀ s : S.bundle.Fiber p,
    endMatrixOp M (ASDReference.endCoefficient S.bundle e p s) =
      ASDReference.endCoefficient S.bundle e p
        (ASDAdjoint.AdjointFiber.toEnd _ (F p ![v,w]) s)

-- The normalized comparison is made on a neighborhood; equality at one point would
-- not identify the derivative occurring in the Cartan expression.
theorem the_same_actual_unclocked_end_tube_reads_its_geometric_cartan_curvature :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} d ν omega), S.GeometryConditions → (ν : ℝ) ≠ 0 →
    letI := S.completion.ambientT2
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ (e : Bool) (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
      ActualUncutEndRead S e c →
    ∀ (G : IntrinsicGenerator (ASDGeometry.endKnot (K := K) e)) (i : Fin G.arity)
      (A : ASDConfiguration.SmoothSU2Connection S.bundle)
      (R : EndRestrictionOutput S A.val.val) (F : ASDClosedGraph.TwoForm S.bundle),
      ASDClosedGraph.CurvatureRepresents S.bundle A.val.val F →
    let X := ℝ × (ℝ × ℂ)
    let I := 𝓘(ℝ, X)
    let Q : X → NativeP S :=
      fun x => (c (endTimeCylinder K e (x.2.1,G.tori.q i (x.1,x.2.2)))).val
    let O : Set X := {x | 1 < x.2.1 ∧ ‖x.2.2‖ < 1}
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    ∃ (D : NativeP S → NativeP S → Matrix2) (B : X → X →L[ℝ] Matrix2),
      IsOpen O ∧ ContDiffOn ℝ ∞ B O ∧
      (∀ x ∈ O, ∀ v, B x v ∈ su2) ∧
      (∀ x ∈ O, ∀ a, D a (Q x) ∈ SU2 ∧
        ∀ w, op (D a (Q x)) (restrictedFrame S.bundle a (Q x) w) =
          ASDReference.endCoefficient S.bundle e (Q x) w) ∧
      (∀ x ∈ O, ∀ a χ, Q x ∈ complementFrameDomain S.bundle a →
        (∀ j, ASDConfiguration.SmoothSection S.bundle (cutColumn S.bundle a χ j)) →
        χ =ᶠ[𝓝 (Q x)] (fun _ => 1) → ∀ v,
          B x v = (D a (Q x) * cutColumnMatrix S.bundle a χ A (Q x) (mfderiv I (𝓡 4) Q x v) -
            fderiv ℝ (D a ∘ Q) x v) * star (D a (Q x))) ∧
      (∀ (r : Completion.PositiveTime) (hr : 1 < r.val) (t : ℝ) (z : ℂ), ‖z‖ < 1 →
        let β := fun s : ℝ => G.tori.q i (s,z)
        B (t,(r.val,z)) (1,(0,0)) =
          (R.connection e r hr).val (β t) (realCurveTangent (𝓡 3) β t)) ∧
      ∀ x ∈ O, ∀ (v w : X) (s : S.bundle.Fiber (Q x)),
        op (matrixFormCurvature B x v w) (ASDReference.endCoefficient S.bundle e (Q x) s) =
          ASDReference.endCoefficient S.bundle e (Q x)
            (ASDAdjoint.AdjointFiber.toEnd _
              (F (Q x) ![mfderiv I (𝓡 4) Q x v,mfderiv I (𝓡 4) Q x w]) s) := by
  classical
  intro K d ν omega S hS hν
  let _ := S.completion.ambientT2
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  intro e c hc G i A R F hF X I Q O op
  let E := S.bundle
  let P := NativeP S
  let J := 𝓘(ℝ, Model 4)
  let End : Set P := Subtype.val ⁻¹' range (ASDGeometry.openEndMap (d := d) e)
  let EndSlice : Set P := {p | ∃ r : Completion.PositiveTime,
    ∃ z : Complement (ASDGeometry.endKnot (K := K) e), p = endSlice S.completion e r z}
  have hEndSlice : End ⊆ EndSlice := by
    intro p hp
    obtain ⟨r, hr⟩ := hp
    have hOff : ASDGeometry.openEndMap (d := d) e r ∉ range (Completion.surfaceMap d) := by
      rw [hr]
      exact p.property
    let z : Complement (ASDGeometry.endKnot (K := K) e) :=
      ⟨r.1, (endOffAxis_iff S.completion e r).mp hOff⟩
    refine ⟨r.2,z,Subtype.ext ?_⟩
    change p.val = ASDGeometry.openEndMap (d := d) e (sliceParameter e r.2 z)
    simpa [sliceParameter,z] using hr.symm
  have hQEnd (x : X) (hx : x ∈ O) : Q x ∈ End := by
    let r : Completion.PositiveTime := ⟨x.2.1,zero_lt_one.trans hx.1⟩
    let z := G.tori.q i (x.1,x.2.2)
    refine ⟨sliceParameter e r z,?_⟩
    symm
    rw [show (Q x).val =
      canonicalEndPoint (disk := d) e (endTimeCylinder K e (x.2.1,z)) from hc.1 _]
    simp only [canonicalEndPoint, endTimeCylinder, dite_eq_left hx.1, sliceParameter]
    rfl
  have hQ (x : X) (hx : x ∈ O) : ContMDiffAt I (𝓡 4) ∞ Q x :=
    (the_actual_end_torus_has_its_joint_germ_and_prior_native_velocity_bound S hS hν e c hc G i).1
      x hx.1 hx.2.le
  obtain ⟨D,B,hO,hB,hLie,hD,hFormula,hTrace⟩ :=
    the_unclocked_actual_tube_has_one_smooth_end_frame_coefficient_with_its_true_spatial_read
      S hS hν e c hc G i A R
  obtain ⟨D',_,hChart⟩ := the_normalized_end_germ_has_the_same_native_cartan_curvature S e
  obtain ⟨D₀,_,_,hD₀,_,_,_⟩ :=
    a_single_actual_connection_reading_on_both_sides_of_the_cutoff_gives_the_required_original_transport S e
  refine ⟨D,B,hO,hB,hLie,hD,hFormula,hTrace,?_⟩
  intro x hx v w
  let Cx := extChartAt (𝓡 4) (Q x)
  let φ : Model 4 → P := Cx.symm
  let q : X → Model 4 := Cx ∘ Q
  let L := fun y => mfderiv J (𝓡 4) φ y
  obtain ⟨a,χ,U,g,hU,hxU,hTarget,hInto,hcols,hChartRows⟩ :=
    hChart (Q x) (hQEnd x hx) A F hF
  let T := coordinatePullback (𝓡 4) (cutColumnMatrix E a χ A) φ
  let C := gaugeTransformForm T g
  have hSource : Q x ∈ Cx.source := mem_extChartAt_source (Q x)
  have hSourceAt {y : X} (hy : y ∈ O) (hs : Q y ∈ Cx.source) :
      ContDiffAt ℝ ∞ q y := by
    have hm : ContMDiffAt (𝓡 4) J ∞ Cx (Q y) :=
      contMDiffAt_extChartAt' (by simpa only [Cx,extChartAt_source] using hs)
    exact (hm.comp y (hQ y hy)).contDiffAt
  have hPhiAt {z : Model 4} (hz : z ∈ U) : ContMDiffAt J (𝓡 4) ∞ φ z :=
    ((contMDiffOn_extChartAt_symm (I := 𝓡 4) (n := ∞) (Q x)) z (hTarget hz)).contMDiffAt
      ((isOpen_extChartAt_target (Q x)).mem_nhds (hTarget hz))
  have hInvAt {y : X} (hy : y ∈ O) (hs : Q y ∈ Cx.source) :
      φ ∘ q =ᶠ[𝓝 y] Q := by
    filter_upwards [(hQ y hy).continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source (Q x)).mem_nhds hs)] with y' hy'
    exact Cx.left_inv hy'
  have hVel {y : X} (hy : y ∈ O) (hs : Q y ∈ Cx.source) (hu : q y ∈ U) (k : X) :
      L (q y) (fderiv ℝ q y k) = mfderiv I (𝓡 4) Q y k := by
    have hloc := hInvAt hy hs
    have hp : φ (q y) = Q y := Cx.left_inv hs
    have hcast (v : TangentSpace (𝓡 4) (Q y)) :
        tangentSpaceCast (𝓡 4) (Q y) (φ (q y)) v = v := by
      rw [hp]
      rfl
    calc
      _ = mfderiv I (𝓡 4) (φ ∘ q) y k := by
        rw [mfderiv_comp y ((hPhiAt hu).mdifferentiableAt (by simp))
          ((hSourceAt hy hs).differentiableAt (by simp)).mdifferentiableAt,
          mfderiv_eq_fderiv]
        rfl
      _ = mfderiv I (𝓡 4) Q y k := by
        rw [hloc.mfderiv_eq]
        exact hcast _
  have hG {z : Model 4} (hz : z ∈ U) :
      (g z : Matrix2) = D₀ a (φ z) := by
    rcases hChartRows z hz with ⟨_,_,_,_,_,hg,hRead,_,_⟩
    rw [hg]
    exact matrix_eq_of_restricted_reads S e a (φ z) _ _ hRead
      (hD₀ _ (hEndSlice (hInto hz)) a).2.1
  have hGS {z : Model 4} (hz : z ∈ U) :
      ContDiffAt ℝ ∞ (fun z => (g z : Matrix2)) z := by
    have hDom := (hChartRows z hz).2.1
    have hDAt := (hD₀ _ (hEndSlice (hInto hz)) a).2.2 hDom
    have hs : ContDiffAt ℝ ∞ (D₀ a ∘ φ) z :=
      (hDAt.comp z (hPhiAt hz)).contDiffAt
    have hlocal : ∀ᶠ z' in 𝓝 z, z' ∈ U := hU.mem_nhds hz
    exact hs.congr_of_eventuallyEq (hlocal.mono (fun _ hz' => hG hz'))
  let Good : X → Prop := fun y => y ∈ O ∧ Q y ∈ Cx.source ∧ q y ∈ U
  have hGood {y : X} (hy : Good y) : ∀ᶠ y' in 𝓝 y, Good y' := by
    have hO' : ∀ᶠ y' in 𝓝 y, y' ∈ O := hO.mem_nhds hy.1
    have hSource' : ∀ᶠ y' in 𝓝 y, Q y' ∈ Cx.source :=
      (hQ y hy.1).continuousAt.preimage_mem_nhds
        ((isOpen_extChartAt_source (Q x)).mem_nhds hy.2.1)
    have hU' : ∀ᶠ y' in 𝓝 y, q y' ∈ U :=
      (hSourceAt hy.1 hy.2.1).continuousAt.preimage_mem_nhds (hU.mem_nhds hy.2.2)
    filter_upwards [hO',hSource',hU'] with y' h1 h2 h3
    exact ⟨h1,h2,h3⟩
  have hxGood : Good x := ⟨hx,hSource,hxU⟩
  have hSame {y : X} (hy : Good y) : (g (q y) : Matrix2) = D a (Q y) := by
    rcases hChartRows (q y) hy.2.2 with ⟨_,_,_,_,_,hg,hRead,_,_⟩
    have hR : FrameReads S e a (φ (q y)) (D' a (φ (q y))) := hRead
    have hPoint : φ (q y) = Q y := Cx.left_inv hy.2.1
    rw [hPoint] at hR
    exact hg.trans ((congrArg (D' a) hPoint).trans
      (matrix_eq_of_restricted_reads S e a (Q y) _ _ hR (hD y hy.1 a).2))
  have hFormGerm : B =ᶠ[𝓝 x] pullbackForm q C := by
    filter_upwards [hGood hxGood] with y hy
    have hPoint : φ (q y) = Q y := Cx.left_inv hy.2.1
    rcases hChartRows (q y) hy.2.2 with ⟨_,hDom,hχ,_,_,_,_,_,_⟩
    change φ (q y) ∈ complementFrameDomain S.bundle a at hDom
    change χ =ᶠ[𝓝 (φ (q y))] (fun _ => 1) at hχ
    rw [hPoint] at hDom hχ
    have he : (fun z => (g (q z) : Matrix2)) =ᶠ[𝓝 y] D a ∘ Q :=
      (hGood hy).mono (fun _ hz => hSame hz)
    have hqd := (hSourceAt hy.1 hy.2.1).differentiableAt (by simp)
    have hgd := (hGS hy.2.2).differentiableAt (by simp)
    have hprod := fderiv_comp y hgd hqd
    have hCut := (coordinatePullback_congr_of_eventuallyEq (𝓡 4)
      (cutColumnMatrix E a χ A) (hInvAt hy.1 hy.2.1)).symm.trans
      (coordinatePullback_comp (𝓡 4) (cutColumnMatrix E a χ A) φ q y
        ((hPhiAt hy.2.2).mdifferentiableAt (by simp))
        hqd)
    apply ContinuousLinearMap.ext
    intro k
    have hder : fderiv ℝ (D a ∘ Q) y k =
        fderiv ℝ (fun z => (g z : Matrix2)) (q y) (fderiv ℝ q y k) := by
      rw [← he.fderiv_eq]
      exact DFunLike.congr_fun hprod k
    have ht := DFunLike.congr_fun hCut k
    change cutColumnMatrix E a χ A (Q y) (mfderiv I (𝓡 4) Q y k) =
      T (q y) (fderiv ℝ q y k) at ht
    change B y k = gaugeTransformForm T g (q y) (fderiv ℝ q y k)
    rw [hFormula y hy.1 a χ hDom hcols hχ k, ht, hder, gaugeTransformForm_apply]
    rw [sub_mul]
    have hStar : (((g (q y))⁻¹ : SU2) : Matrix2) = star (D a (Q y)) := by
      change star (g (q y) : Matrix2) = _
      rw [hSame hy]
    rw [hStar, hSame hy]
  have hcurv : matrixFormCurvature B x v w =
      matrixFormCurvature C (q x) (fderiv ℝ q x v) (fderiv ℝ q x w) := by
    rw [matrixFormCurvature_congr_of_eventuallyEq hFormGerm]
    exact matrixFormCurvature_pullback q C x v w
      ((hChartRows (q x) hxU).2.2.2.2.1.differentiableAt (by simp))
      ((hSourceAt hx hSource).of_le (by simp))
  -- Isolate the two transported directions as elements of the fixed model before
  -- rewriting the dependent fiber base of the physical action.
  let dV : Model 4 := L (q x) (fderiv ℝ q x v)
  let dW : Model 4 := L (q x) (fderiv ℝ q x w)
  let VQ : Model 4 := mfderiv I (𝓡 4) Q x v
  let WQ : Model 4 := mfderiv I (𝓡 4) Q x w
  have hV : dV = VQ := hVel hx hSource hxU v
  have hW : dW = WQ := hVel hx hSource hxU w
  have hR : CurvatureReads S e F (φ (q x)) dV dW
        (matrixFormCurvature C (q x) (fderiv ℝ q x v) (fderiv ℝ q x w)) :=
    fun s => ((hChartRows (q x) hxU).2.2.2.2.2.2.2.2
      (fderiv ℝ q x v) (fderiv ℝ q x w) s).2
  have hp : φ (q x) = Q x := Cx.left_inv hSource
  rw [hp, hV, hW, ← hcurv] at hR
  exact hR

#print axioms the_same_actual_unclocked_end_tube_reads_its_geometric_cartan_curvature

end KnotHolonomy.ProofExecution20261113.OriginalUnclockedEndTubeHasItsGeometricCartanCurvature
