import KnotHolonomy.ContractRevision20261020.NativeProductEndFields
import KnotHolonomy.ContractRevision20261020.NativeProductEndHilbertSpatial
import KnotHolonomy.ContractRevision20261020.NativeGlobalTangentValues

/-! The actual Cartan derivative of the original smooth perturbation on
the original product end is the actual native D1 of its SAME spatial
restriction. The proof supplies global physical tests with matching
germs and transports their genuine bracket. No temporal gauge, product
connection hypothesis or independent spatial one-form is introduced. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold Matrix

namespace KnotHolonomy.ContractRevision20261020.NativeProductEndCartan
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint CovariantSobolev
open NativeProductEndFields NativeProductEndInverse NativeProductEndSmoothOneForm
open NativeProductEndElectricForm NativeProductEndAdjointFrame NativeProductEndHilbertSpatial
open NativeProductEndHilbertConnection NativeEndTranslation NativeEndParameterGeometry
open NativeCovariantCalculus NativeGlobalTangentValues NativeCurvatureUniqueness PositiveWeightSupply
open NativeReferenceCurvatureFromSolution

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)

theorem nativeProductEndLeftPushforward_atSlice (side : Bool)
    (anchor : physicalEndOpen G side)
    (Y : (x : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side)) → TangentSpace (𝓡 3) x)
    (t : Completion.PositiveTime)
    (x : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side)) :
    nativeProductEndPushforward G side anchor (fun p => (Y p.1,0))
        (nativeProductEndSlicePoint G side t x) =
      nativeProductEndSpatialLift (G := G) side (x.val,t)
        ((nativeOpenEnd_offAxis_iff G side (x.val,t)).mpr x.property) (Y x) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  rw [nativeProductEndSlicePoint,nativeProductEndPushforward_atPoint,
    nativeProductEndPoint_mfderiv,nativeProductEndSpatialLift_apply]
  rfl

/-- A genuine same physical germ gives exactly the same section germ on
the actual slice, in the original retained Hilbert frame. -/
theorem nativeProductEndContraction_slice_germ (side : Bool)
    (a : CovariantTensor E 1) (anchor : physicalEndOpen G side)
    (Y : (x : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side)) → TangentSpace (𝓡 3) x)
    (W : ASDConfiguration.VectorField (G := G)) (t : Completion.PositiveTime)
    (x : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side))
    (hW : W =ᶠ[𝓝 (nativeProductEndSlicePoint G side t x)]
      nativeProductEndPushforward G side anchor (fun p => (Y p.1,0))) :
    nativeProductEndHilbertSlice E side (fun q => oneFormLinear a q (W q)) t =ᶠ[𝓝 x]
      (fun y => nativeProductEndSpatialOneForm G E a side t y (Y y)) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  filter_upwards [(nativeProductEndSlicePoint_contMDiff G side t x).continuousAt hW]
    with y hy
  rw [nativeProductEndHilbertSlice,nativeProductEndHilbertSection_apply E side _
    (y.val,t) ((nativeOpenEnd_offAxis_iff G side (y.val,t)).mpr y.property)]
  change nativeProductEndHilbertFrame E side (y.val,t) _
    (oneFormLinear a (nativeProductEndSlicePoint G side t y)
      (W (nativeProductEndSlicePoint G side t y))) = _
  rw [hy,nativeProductEndLeftPushforward_atSlice]
  rfl

/-- Locality of the original native Hilbert connection follows directly
from its actual manifold derivative and actual zeroth-order action. -/
theorem nativeBoundaryHilbertConnection_germ
    (B : ASDReference.BoundaryConnections (K := K)) (side : Bool)
    (f g : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side) → SU2HilbertTrace.HilbertSU2)
    (x : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side))
    (hfg : f =ᶠ[𝓝 x] g) (v : TangentSpace (𝓡 3) x) :
    hilbertNativeAdjointConnection (𝓡 3) (B side).val (B side).property.1 f x v =
      hilbertNativeAdjointConnection (𝓡 3) (B side).val (B side).property.1 g x v := by
  have hd : mvfderiv (𝓡 3) f x = mvfderiv (𝓡 3) g x := hfg.mfderiv_eq
  rw [hilbertNativeAdjointConnection_apply,hilbertNativeAdjointConnection_apply,
    hd,hfg.self_of_nhds]

variable (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)
  (B : ASDReference.BoundaryConnections (K := K))
  (hA : ASDReference.EndReferenceCondition E B Aref)

include hA in
/-- The exact original Cartan-to-native-D1 identity on genuine boundary
test fields. Every physical test needed by the original Cartan law is
constructed with the same actual lifted germ. -/
theorem nativeProductEndCartan_spatial_fields (side : Bool)
    (a : CovariantTensor E 1)
    (ha : letI := G.ambientCharts; letI := G.ambientManifold
      letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      SmoothTensor AdjointModel a)
    (t : Completion.PositiveTime) (ht : 1 < t.val)
    (x : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side))
    (X Y : (y : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side)) → TangentSpace (𝓡 3) y)
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun y => (⟨y,X y⟩ : TangentBundle (𝓡 3) _)))
    (hY : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun y => (⟨y,Y y⟩ : TangentBundle (𝓡 3) _))) :
    let hp := (nativeOpenEnd_offAxis_iff G side (x.val,t)).mpr x.property
    let q := nativeProductEndSlicePoint G side t x
    nativeProductEndHilbertFrame E side (x.val,t) hp
      (nativeCartanForm E J Aref Dref a ha q
        ![nativeProductEndSpatialLift (G := G) side (x.val,t) hp (X x),
          nativeProductEndSpatialLift (G := G) side (x.val,t) hp (Y x)]) =
      nativeSmoothD1 (hilbertNativeAdjointConnection (𝓡 3) (B side).val (B side).property.1)
        (nativeProductEndSpatialSmoothOneForm G E J a ha side t) x (X x) (Y x) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  dsimp only
  let hp := (nativeOpenEnd_offAxis_iff G side (x.val,t)).mpr x.property
  let q := nativeProductEndSlicePoint G side t x
  let anchor : physicalEndOpen G side := ⟨q,⟨(x.val,t),rfl⟩⟩
  let LX := nativeProductEndPushforward G side anchor (fun p => (X p.1,0))
  let LY := nativeProductEndPushforward G side anchor (fun p => (Y p.1,0))
  obtain ⟨Z,hZ,heZ⟩ := nativeProductEndPushforward_globalExtension G side anchor
    (fun p => (X p.1,0)) (nativeProductEndLeftLift_contMDiff side X hX) q ⟨(x.val,t),rfl⟩
  obtain ⟨W,hW,heW⟩ := nativeProductEndPushforward_globalExtension G side anchor
    (fun p => (Y p.1,0)) (nativeProductEndLeftLift_contMDiff side Y hY) q ⟨(x.val,t),rfl⟩
  have hZq : Z q = nativeProductEndSpatialLift (G := G) side (x.val,t) hp (X x) :=
    heZ.self_of_nhds.trans (nativeProductEndLeftPushforward_atSlice side anchor X t x)
  have hWq : W q = nativeProductEndSpatialLift (G := G) side (x.val,t) hp (Y x) :=
    heW.self_of_nhds.trans (nativeProductEndLeftPushforward_atSlice side anchor Y t x)
  have hbr : _root_.VectorField.mlieBracket (𝓡 4) Z W q =
      nativeProductEndSpatialLift (G := G) side (x.val,t) hp
        (_root_.VectorField.mlieBracket (𝓡 3) X Y x) := by
    rw [heZ.mlieBracket_vectorField_eq heW]
    have h := nativeProductEndLeftPushforward_mlieBracket G side anchor X Y hX hY (x,t)
    rw [nativeProductEndPoint_mfderiv] at h
    rw [nativeProductEndSpatialLift_apply]
    exact h
  let TX : Section E := fun y => oneFormLinear a y (Z y)
  let TY : Section E := fun y => oneFormLinear a y (W y)
  have hTX : SmoothSection E J TX := originalOneForm_contraction_smooth E J a ha Z hZ
  have hTY : SmoothSection E J TY := originalOneForm_contraction_smooth E J a ha W hW
  have hgX := nativeProductEndContraction_slice_germ E side a anchor X Z t x heZ
  have hgY := nativeProductEndContraction_slice_germ E side a anchor Y W t x heW
  have hDX := nativeProductEndHilbertConnection_spatial E J Aref Dref B hA
    side TX hTX t ht x (Y x)
  have hDY := nativeProductEndHilbertConnection_spatial E J Aref Dref B hA
    side TY hTY t ht x (X x)
  dsimp only at hDX hDY
  rw [nativeBoundaryHilbertConnection_germ B side _ _ x hgX (Y x)] at hDX
  rw [nativeBoundaryHilbertConnection_germ B side _ _ x hgY (X x)] at hDY
  have hC := congrArg (nativeProductEndHilbertFrame E side (x.val,t) hp)
    (nativeCartanForm_apply E J Aref Dref a ha Z W hZ hW q)
  change nativeProductEndHilbertFrame E side (x.val,t) hp
      (nativeCartanForm E J Aref Dref a ha q ![Z q,W q]) =
    nativeProductEndHilbertFrame E side (x.val,t) hp
      (Dref.val TY q (Z q) - Dref.val TX q (W q) -
        oneFormLinear a q (_root_.VectorField.mlieBracket (𝓡 4) Z W q)) at hC
  rw [map_sub,map_sub,hZq,hWq,hbr] at hC
  have hD := congrArg₂ (fun u v : SU2HilbertTrace.HilbertSU2 => u-v) hDY hDX
  have hDbr := congrArg (fun u : SU2HilbertTrace.HilbertSU2 =>
    u - nativeProductEndHilbertFrame E side (x.val,t) hp
      (oneFormLinear a q (nativeProductEndSpatialLift (G := G) side (x.val,t) hp
        (_root_.VectorField.mlieBracket (𝓡 3) X Y x)))) hD
  rw [nativeSmoothD1_apply,nativeCovariantExteriorDerivative_apply _ _ _
    ((hX x).mdifferentiableAt (by simp)) ((hY x).mdifferentiableAt (by simp))]
  exact hC.trans hDbr

include hA in
/-- Full tangent identity for the SAME original smooth perturbation.
All global test fields are supplied internally by the actual tangent
bundle; the conclusion contains no extra vector-field witnesses. -/
theorem nativeProductEndCartan_spatial (side : Bool)
    (a : CovariantTensor E 1)
    (ha : letI := G.ambientCharts; letI := G.ambientManifold
      letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      SmoothTensor AdjointModel a)
    (t : Completion.PositiveTime) (ht : 1 < t.val)
    (x : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side))
    (v w : TangentSpace (𝓡 3) x) :
    let hp := (nativeOpenEnd_offAxis_iff G side (x.val,t)).mpr x.property
    let q := nativeProductEndSlicePoint G side t x
    nativeProductEndHilbertFrame E side (x.val,t) hp
      (nativeCartanForm E J Aref Dref a ha q
        ![nativeProductEndSpatialLift (G := G) side (x.val,t) hp v,
          nativeProductEndSpatialLift (G := G) side (x.val,t) hp w]) =
      nativeSmoothD1 (hilbertNativeAdjointConnection (𝓡 3) (B side).val (B side).property.1)
        (nativeProductEndSpatialSmoothOneForm G E J a ha side t) x v w := by
  obtain ⟨X,hX,hval⟩ := exists_globalSmoothTangentValues (n := 3) x ![v,w]
  have h0 : X 0 x = v := by simpa only [Matrix.cons_val_zero] using hval 0
  have h1 : X 1 x = w := by simpa only [Matrix.cons_val_one,Matrix.cons_val_zero] using hval 1
  have h := nativeProductEndCartan_spatial_fields E J Aref Dref B hA side a ha t ht x
    (X 0) (X 1) (hX 0) (hX 1)
  simpa only [h0,h1] using h

#print axioms nativeProductEndCartan_spatial

end KnotHolonomy.ContractRevision20261020.NativeProductEndCartan
