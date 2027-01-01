import KnotHolonomy.FullContracts20261013.ASDWeightedGauge
import KnotHolonomy.ContractRevision20261026.NativeActualBoundaryNormalEndReferenceBundle
import KnotHolonomy.ContractRevision20261027.NativeActualBoundaryAtlasModelBundle

/-!
Exact original fixed EndGeometry / Adjoint.Geometry of the same E.bundle.
All six individually SOURCE-passed bodies are retained byte-for-byte after
their import blocks, in the original dependency order and isolated sections.
The original Hom-induced total topology, half-trace Frobenius norm, full
complement unitary cover and joint all-vector maps remain literal.

NormalEnd95 and the future ACTUALLY qualified AtlasModel73 owner stay external.
The latter supplies its original conjugation9; those nine bodies and the old
SOURCE136/28/46 owners are not copied or imported into this new owner.
The currently failed strict98 attempt is evidence only, not an authority.
Historical UNEXECUTED comments inside exact bodies are left untouched; the
bound original diagnostic receipts describe those bodies' actual state.

This assembly itself is UNEXECUTED. Its whole SOURCE, original all-owned and
axiom/same-source gates, external restore and formal adoption remain pending.
No full cover, joint Raw compatibility, weighted analytic transport, or full
03.06 / Thom--Euler / 6--10 contract completion follows from this assembly.
-/


section FixedEndGeometryExactBody01

/-!
Actual topology comparisons for the SAME predetermined End(E) and adjoint
fibers over the original complement. The normalized Frobenius fiber norm
is never replaced by the operator norm. Its existing operatorEquiv supplies
the fiber homeomorphism, while the TOTAL topology is exactly the original
ASDWeightedGauge.endTotalTopology / ASDAdjoint.adjointTotalTopology.

These are actual maps, equivalences and inducing proofs, with no topology,
frame, regularity or geometry premise. They are the fixed-topology input
for the subsequent actual local unitary conjugation trivializations.
They do not by themselves construct EndGeometry or Adjoint.Geometry.

UNEXECUTED. No SOURCE, strict, restoration or adoption credit is asserted.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Bundle Topology
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors


namespace KnotHolonomy.ContractRevision20261027.NativeActualFixedEndTopology

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
variable (E : FramedSU2Bundle.{u} d G)

private abbrev ActualEndTotal :=
  TotalSpace ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E)

private abbrev ActualAdjointTotal :=
  TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E)

private abbrev OriginalHomTotal :=
  TotalSpace ASDAdjoint.EndModel (ASDAdjoint.EndFiber E)

/-- The literal same base point and actual continuous complex endomorphism. -/
def actualEndTotalEquiv : ActualEndTotal E ≃ OriginalHomTotal E where
  toFun p := ⟨p.proj, ASDAdjoint.FrobeniusEnd.toEnd _ p.snd⟩
  invFun p := ⟨p.proj, (ASDAdjoint.FrobeniusEnd.operatorEquiv (E.Fiber p.proj)).symm p.snd⟩
  left_inv p := by cases p; rfl
  right_inv p := by cases p; rfl

theorem actualEndTotalEquiv_apply (p : ActualEndTotal E) :
    actualEndTotalEquiv E p =
      (⟨p.proj, ASDAdjoint.FrobeniusEnd.toEnd _ p.snd⟩ : OriginalHomTotal E) := rfl

/-- Exactly the ORIGINAL fixed induced total topology; no prebundle topology
is installed in its place. -/
theorem actualEndTotalEquiv_isInducing : IsInducing (actualEndTotalEquiv E) :=
  IsInducing.induced (actualEndTotalEquiv E)

/-- The actual total identity is a homeomorphism, without a norm-equality claim. -/
def actualEndTotalHomeomorph : ActualEndTotal E ≃ₜ OriginalHomTotal E :=
  (actualEndTotalEquiv E).toHomeomorphOfIsInducing (actualEndTotalEquiv_isInducing E)

/-- The required fiber inclusion is inducing for the ORIGINAL Frobenius norm
and the ORIGINAL fixed total topology. -/
theorem actualEndFiberMk_isInducing (q : ASDGeometry.Complement G) :
    IsInducing (@TotalSpace.mk (ASDGeometry.Complement G) ASDWeightedGauge.EndModel
      (ASDWeightedGauge.EndFiber E) q) := by
  apply (actualEndTotalEquiv_isInducing E).of_comp_iff.mp
  exact (FiberBundle.totalSpaceMk_isInducing ASDAdjoint.EndModel (ASDAdjoint.EndFiber E) q).comp
    (ASDAdjoint.FrobeniusEnd.operatorEquiv (E.Fiber q)).toHomeomorph.isInducing

/-- Literal skew-traceless actual endomorphism included into the original Hom bundle. -/
def actualAdjointToHom (p : ActualAdjointTotal E) : OriginalHomTotal E :=
  ⟨p.proj, ASDAdjoint.AdjointFiber.toEnd _ p.snd⟩

theorem actualAdjointToHom_isInducing : IsInducing (actualAdjointToHom E) :=
  IsInducing.induced (actualAdjointToHom E)

theorem actualAdjointToHom_injective : Injective (actualAdjointToHom E) := by
  rintro ⟨p, T⟩ ⟨q, S⟩ h
  have hpq : p = q := congrArg TotalSpace.proj h
  subst q
  have hTS : ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) T =
      ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) S :=
    TotalSpace.mk_injective p h
  have he : T = S := Subtype.ext hTS
  subst S
  rfl

/-- Same underlying adjoint element, now in the ORIGINAL Frobenius End total space. -/
def actualAdjointToEnd (p : ActualAdjointTotal E) : ActualEndTotal E :=
  ⟨p.proj, p.snd.val⟩

/-- The original adjoint induced Hom topology also equals the subspace topology
through the actual Frobenius End inclusion. This is proved, not substituted. -/
theorem actualAdjointToEnd_isInducing : IsInducing (actualAdjointToEnd E) := by
  apply (actualEndTotalEquiv_isInducing E).of_comp_iff.mp
  exact actualAdjointToHom_isInducing E

/-- The predetermined real skew-traceless fiber has its original inherited
Frobenius topology when included into the actual adjoint total space. -/
theorem actualAdjointFiberMk_isInducing (q : ASDGeometry.Complement G) :
    IsInducing (@TotalSpace.mk (ASDGeometry.Complement G) ASDAdjoint.AdjointModel
      (ASDAdjoint.Fiber E) q) := by
  apply (actualAdjointToHom_isInducing E).of_comp_iff.mp
  exact (FiberBundle.totalSpaceMk_isInducing ASDAdjoint.EndModel (ASDAdjoint.EndFiber E) q).comp
    ((ASDAdjoint.FrobeniusEnd.operatorEquiv (E.Fiber q)).toHomeomorph.isInducing.comp
      IsInducing.subtypeVal)

end KnotHolonomy.ContractRevision20261027.NativeActualFixedEndTopology
end
end FixedEndGeometryExactBody01

section FixedEndGeometryExactBody02

/-!
The SAME actual E.bundle local unitary cover restricted to the entire original
complement. Both total maps are proved jointly C-infinity, with the ORIGINAL
pullback total topology and original norm/fiber dictionaries. No section,
frame, extension or regularity hypothesis is requested from the final outputs.

The internal general pullback-map lemma is used with the actual qualified
ambient unitary frame and its actual matrix regularity. The original local
cover is not replaced by an arbitrary trivialization or an abstract isometry.

UNEXECUTED candidate. It requires the actual136 ->28 ->46 owner SOURCE closure;
full EndGeometry/Adjoint.Geometry and their native derivatives remain separate.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Topology Bundle Manifold
open scoped Manifold ContDiff Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDSectors
open KnotHolonomy.ContractRevision20261026
open KnotHolonomy.ContractRevision20261027


namespace KnotHolonomy.ContractRevision20261027.NativeActualComplementUnitaryCover

universe u
local notation "IF" => (ModelWithCorners.prod (𝓡 4) 𝓘(ℝ, SU2Model))

section OpenCover
variable {M : Type} [TopologicalSpace M] [ChartedSpace (Model 4) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [NormalSpace M] [SigmaCompactSpace M]
  (B : NativeSU2Bundle.{u} M) (U : TopologicalSpace.Opens M)
local notation "V" => ((Subtype.val : U → M) *ᵖ B.Fiber)

local instance restrictedFiberBundle : FiberBundle SU2Model V :=
  NativeOpenSectionExtension.openFiberBundle B U
local instance restrictedRealVectorBundle : VectorBundle ℝ SU2Model V :=
  NativeOpenSectionExtension.openRealVectorBundle B U
local instance restrictedSmoothVectorBundle : ContMDiffVectorBundle ∞ SU2Model V (𝓡 4) :=
  NativeOpenSectionExtension.openSmoothVectorBundle B U

private def restrictedDomain (a : U) : TopologicalSpace.Opens U :=
  ⟨{q | q.val ∈ NativeActualAmbientUnitaryCover.domain B a.val},
    (NativeActualAmbientUnitaryCover.domain B a.val).isOpen.preimage continuous_subtype_val⟩

private theorem restrictedDomain_self (a : U) : a ∈ restrictedDomain B U a :=
  NativeActualAmbientUnitaryCover.mem_domain_self B a.val

private def restrictedCoordinates (a : U) (q : restrictedDomain B U a) :
    B.Fiber q.val.val ≃ₗᵢ[ℂ] SU2Model :=
  NativeActualAmbientUnitaryCover.coordinates B a.val ⟨q.val.val, q.property⟩

private def restrictedCoordinateMap (a q : U) : B.Fiber q.val →L[ℂ] SU2Model :=
  NativeActualUnitaryLocalConnection.coordinateMap B a.val q.val

private def restrictedFrameMap (a q : U) : SU2Model →L[ℂ] B.Fiber q.val :=
  NativeActualUnitaryLocalConnection.frameMap B a.val q.val

section GeneralPullbackMap
variable {X EX HX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX]
  [TopologicalSpace HX] [TopologicalSpace X] [ChartedSpace HX X]
  (IX : ModelWithCorners ℝ EX HX)

/-- Used below with the actual frame evaluation; no such premise is an output input. -/
private theorem restrictedTotal_contMDiffAt
    (f : X → U) (a : (x : X) → B.Fiber (f x).val) (x : X)
    (hf : ContMDiffAt IX (𝓡 4) ∞ f x)
    (ha : ContMDiffAt IX IF ∞
      (fun y : X => (⟨(f y).val, a y⟩ : TotalSpace SU2Model B.Fiber)) x) :
    ContMDiffAt IX IF ∞
      (fun y : X => (⟨f y, a y⟩ : TotalSpace SU2Model V)) x := by
  let e := trivializationAt SU2Model B.Fiber (f x).val
  let inc : C(U, M) := ⟨Subtype.val, continuous_subtype_val⟩
  letI : ContMDiffVectorBundle ∞ SU2Model ((inc : U → M) *ᵖ B.Fiber) (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle B U
  let ep := e.pullback inc
  letI : MemTrivializationAtlas ep := ⟨⟨e, inferInstance, rfl⟩⟩
  have hx : (f x).val ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  have hc := ((e.contMDiffAt_iff (IM := IX) (IB := 𝓡 4) (n := ∞)
    (f := fun y : X => (⟨(f y).val, a y⟩ : TotalSpace SU2Model B.Fiber))
    (x₀ := x) (e.mem_source.mpr hx)).mp ha).2
  apply (ep.contMDiffAt_iff (IM := IX) (IB := 𝓡 4) (n := ∞)
    (f := fun y : X => (⟨f y, a y⟩ : TotalSpace SU2Model V))
    (x₀ := x) (ep.mem_source.mpr hx)).mpr
  exact ⟨hf, hc⟩

end GeneralPullbackMap

private theorem restrictedFrameTotal_contMDiffOn (a : U) :
    ContMDiffOn IF IF ∞
      (fun z : U × SU2Model => (⟨z.1, restrictedFrameMap B U a z.1 z.2⟩ : TotalSpace SU2Model V))
      (Prod.fst ⁻¹' (restrictedDomain B U a : Set U)) := by
  have hi := contMDiff_subtype_val (I := 𝓡 4) (U := U) (n := ∞)
  have hp : ContMDiff IF IF ∞ (fun z : U × SU2Model => (z.1.val, z.2)) :=
    (hi.comp contMDiff_fst).prodMk contMDiff_snd
  have hF : ContMDiffOn IF IF ∞
      (fun z : U × SU2Model =>
        (⟨z.1.val, restrictedFrameMap B U a z.1 z.2⟩ : TotalSpace SU2Model B.Fiber))
      (Prod.fst ⁻¹' (restrictedDomain B U a : Set U)) :=
    (NativeActualUnitaryLocalConnection.frameTotal_contMDiffOn B a.val).comp hp.contMDiffOn
      (fun z hz => hz)
  intro z hz
  have hAt := (hF z hz).contMDiffAt
    (((restrictedDomain B U a).isOpen.preimage continuous_fst).mem_nhds hz)
  exact (restrictedTotal_contMDiffAt B U IF Prod.fst
    (fun y : U × SU2Model => restrictedFrameMap B U a y.1 y.2) z contMDiffAt_fst hAt).contMDiffWithinAt

private theorem restrictedCoordinatesTotal_contMDiffOn (a : U) :
    ContMDiffOn IF IF ∞
      (fun z : TotalSpace SU2Model V => (z.proj, restrictedCoordinateMap B U a z.proj z.snd))
      (TotalSpace.proj ⁻¹' (restrictedDomain B U a : Set U)) := by
  intro z hz
  apply ContMDiffAt.contMDiffWithinAt
  let e := trivializationAt SU2Model B.Fiber z.proj.val
  let inc : C(U, M) := ⟨Subtype.val, continuous_subtype_val⟩
  letI : ContMDiffVectorBundle ∞ SU2Model ((inc : U → M) *ᵖ B.Fiber) (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle B U
  let ep := e.pullback inc
  letI : MemTrivializationAtlas ep := ⟨⟨e, inferInstance, rfl⟩⟩
  have he : z.proj.val ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  have hp : ContMDiff IF (𝓡 4) ∞ (fun y : TotalSpace SU2Model V => y.proj) :=
    contMDiff_proj V
  have hb := (contMDiff_subtype_val (I := 𝓡 4) (U := U) (n := ∞)).comp hp
  have hc := ((ep.contMDiffAt_iff (IM := IF) (IB := 𝓡 4) (n := ∞)
    (f := id) (x₀ := z) (ep.mem_source.mpr he)).mp contMDiffAt_id).2
  have hm := (NativeActualUnitaryLocalConnection.matrix_contMDiffAt B a.val e hz he).comp z
    hb.contMDiffAt
  have hcoeff : ContMDiffAt IF 𝓘(ℝ, SU2Model) ∞
      (fun y : TotalSpace SU2Model V => restrictedCoordinateMap B U a y.proj y.snd) z := by
    apply (hm.clm_apply hc).congr_of_eventuallyEq
    filter_upwards [hb.continuous.continuousAt (e.open_baseSet.mem_nhds he)] with y hy
    change restrictedCoordinateMap B U a y.proj y.snd =
      restrictedCoordinateMap B U a y.proj
        (e.symmL ℂ y.proj.val (e (⟨y.proj.val, y.snd⟩ : TotalSpace SU2Model B.Fiber)).2)
    have hy' : y.proj.val ∈ e.baseSet := hy
    erw [← Trivialization.continuousLinearMapAt_apply_of_mem ℂ e hy',
      e.symmL_continuousLinearMapAt hy']
  exact hp.contMDiffAt.prodMk hcoeff

end OpenCover

variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G)

/-- The actual ambient local unitary domain restricted to the SAME complement. -/
def actualDomain (a : Complement G) : TopologicalSpace.Opens (Complement G) := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  exact restrictedDomain E.bundle G.complementOpen a

theorem actualDomain_self (a : Complement G) : a ∈ actualDomain G E a := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  exact restrictedDomain_self E.bundle G.complementOpen a

/-- Actual unitary coordinates of the SAME physical fiber. -/
def actualCoordinates (a : Complement G) (q : actualDomain G E a) :
    E.Fiber q.val ≃ₗᵢ[ℂ] SU2Model := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  exact restrictedCoordinates E.bundle G.complementOpen a q

def actualCoordinateMap (a q : Complement G) : E.Fiber q →L[ℂ] SU2Model := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  exact restrictedCoordinateMap E.bundle G.complementOpen a q

def actualFrameMap (a q : Complement G) : SU2Model →L[ℂ] E.Fiber q := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  exact restrictedFrameMap E.bundle G.complementOpen a q

theorem actualCoordinates_on_domain (a : Complement G) (q : actualDomain G E a)
    (v : E.Fiber q.val) : actualCoordinateMap G E a q.val v = actualCoordinates G E a q v := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  change NativeActualUnitaryLocalConnection.coordinateMap E.bundle a.val q.val.val v = _
  have hq : q.val.val ∈ NativeActualAmbientUnitaryCover.domain E.bundle a.val := q.property
  erw [NativeActualUnitaryLocalConnection.coordinateMap, dif_pos hq]
  rfl

theorem actualFrameMap_on_domain (a : Complement G) (q : actualDomain G E a) (v : SU2Model) :
    actualFrameMap G E a q.val v = (actualCoordinates G E a q).symm v := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  change NativeActualUnitaryLocalConnection.frameMap E.bundle a.val q.val.val v = _
  have hq : q.val.val ∈ NativeActualAmbientUnitaryCover.domain E.bundle a.val := q.property
  erw [NativeActualUnitaryLocalConnection.frameMap, dif_pos hq]
  rfl

theorem actualFrameMap_coordinateMap (a q : Complement G) (hq : q ∈ actualDomain G E a)
    (v : E.Fiber q) : actualFrameMap G E a q (actualCoordinateMap G E a q v) = v := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  exact NativeActualUnitaryLocalConnection.frameMap_coordinateMap E.bundle a.val q.val hq v

theorem actualCoordinateMap_frameMap (a q : Complement G) (hq : q ∈ actualDomain G E a)
    (v : SU2Model) : actualCoordinateMap G E a q (actualFrameMap G E a q v) = v := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  exact NativeActualUnitaryLocalConnection.coordinateMap_frameMap E.bundle a.val q.val hq v

/-- Joint base/fiber regularity on the actual original pullback total space. -/
theorem actualFrameTotal_contMDiffOn (a : Complement G) :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
      NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
    ContMDiffOn IF IF ∞
      (fun z : Complement G × SU2Model =>
        (⟨z.1, actualFrameMap G E a z.1 z.2⟩ : TotalSpace SU2Model E.Fiber))
      (Prod.fst ⁻¹' (actualDomain G E a : Set (Complement G))) := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  exact restrictedFrameTotal_contMDiffOn E.bundle G.complementOpen a

/-- Joint inverse coordinates, not merely smoothness of individual sections. -/
theorem actualCoordinatesTotal_contMDiffOn (a : Complement G) :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
      NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
    ContMDiffOn IF IF ∞
      (fun z : TotalSpace SU2Model E.Fiber => (z.proj, actualCoordinateMap G E a z.proj z.snd))
      (TotalSpace.proj ⁻¹' (actualDomain G E a : Set (Complement G))) := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  exact restrictedCoordinatesTotal_contMDiffOn E.bundle G.complementOpen a

theorem actualDomains_cover : (univ : Set (Complement G)) ⊆ ⋃ a, (actualDomain G E a : Set (Complement G)) := by
  intro q hq
  exact mem_iUnion.mpr ⟨q, actualDomain_self G E q⟩

end KnotHolonomy.ContractRevision20261027.NativeActualComplementUnitaryCover
end
end FixedEndGeometryExactBody02

section FixedEndGeometryExactBody03

/-!
Actual coordinate changes of the SAME original local unitary cover, and their
literal End/adjoint conjugations. All regularity premises are discharged using
the actual forward and inverse total maps of that cover on the entire original
complement. No frame, section, topology or smoothness assumption is added.

A finite-dimensional continuous linear left inverse of the actual model
inclusion is used only to detect regularity. On every original overlap the
result is proved equal to the already constructed unitary conjugation with
the original half-trace Frobenius norm. No substitute norm or carrier is used.

These concrete transition families supply the later bundle construction on
the ORIGINAL fixed induced Hom topology. This file alone is not EndGeometry,
Adjoint.Geometry, their native derivatives, joint Raw or weighted transport.
UNEXECUTED. Its actual dependencies need their own whole SOURCE receipts.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Set Function Filter Topology Bundle Manifold
open scoped Manifold ContDiff Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDSectors
open KnotHolonomy.ContractRevision20261026
open KnotHolonomy.ContractRevision20261027
open NativeActualComplementUnitaryCover NativeActualBoundaryAdjointFrame


namespace KnotHolonomy.ContractRevision20261027.NativeActualEndConjugationTransitions

private abbrev Frob := ASDWeightedGauge.EndModel
private abbrev Adj := ASDAdjoint.AdjointModel
private abbrev ROp := SU2Model →L[ℝ] SU2Model

/-- Actual normalized Frobenius endomorphism viewed as its real linear action. -/
def actualEndModelInclusion : Frob →L[ℝ] ROp :=
  (ContinuousLinearMap.restrictScalarsIsometry ℂ SU2Model SU2Model ℝ ℝ).toContinuousLinearMap.comp
    ((ASDAdjoint.FrobeniusEnd.operatorEquiv SU2Model).toContinuousLinearMap.restrictScalars ℝ)

theorem actualEndModelInclusion_injective : Injective actualEndModelInclusion := by
  intro A B h
  apply ContinuousLinearMap.ext
  intro v
  exact congrArg (fun T : ROp => T v) h

/-- A regularity detector; the geometric outputs below remain literal conjugation. -/
def actualEndModelRetraction : ROp →L[ℝ] Frob :=
  actualEndModelInclusion.toLinearMap.leftInverse.toContinuousLinearMap

theorem actualEndModelRetraction_inclusion (T : Frob) :
    actualEndModelRetraction (actualEndModelInclusion T) = T :=
  LinearMap.leftInverse_apply_of_inj
    (LinearMap.ker_eq_bot.mpr actualEndModelInclusion_injective) T

private theorem actualAdjointModelInclusion_injective :
    Injective (ASDAdjoint.AdjointFiber.realEndInclusion SU2Model) := by
  intro A B h
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro v
  exact congrArg (fun T : ROp => T v) h

def actualAdjointModelRetraction : ROp →L[ℝ] Adj :=
  (ASDAdjoint.AdjointFiber.realEndInclusion SU2Model).toLinearMap.leftInverse.toContinuousLinearMap

theorem actualAdjointModelRetraction_inclusion (T : Adj) :
    actualAdjointModelRetraction (ASDAdjoint.AdjointFiber.realEndInclusion SU2Model T) = T :=
  LinearMap.leftInverse_apply_of_inj
    (LinearMap.ker_eq_bot.mpr actualAdjointModelInclusion_injective) T

section LinearFamily
variable {M EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [TopologicalSpace HM] [TopologicalSpace M] [ChartedSpace HM M]
  (I : ModelWithCorners ℝ EM HM)

/-- Applied below to the actual joint unitary-coordinate map. -/
private theorem contMDiffAt_actualOperator_of_apply (f : M → ROp) (x : M)
    (h : ∀ w : SU2Model, ContMDiffAt I 𝓘(ℝ, SU2Model) ∞ (fun y => f y w) x) :
    ContMDiffAt I 𝓘(ℝ, ROp) ∞ f x := by
  let n := Module.finrank ℝ SU2Model
  have hn : n = Module.finrank ℝ (Fin n → ℝ) := (Module.finrank_fin_fun ℝ).symm
  let e₁ : SU2Model ≃L[ℝ] (Fin n → ℝ) := ContinuousLinearEquiv.ofFinrankEq hn
  let e₂ : ROp ≃L[ℝ] (Fin n → SU2Model) :=
    (e₁.arrowCongr (1 : SU2Model ≃L[ℝ] SU2Model)).trans (ContinuousLinearEquiv.piRing (Fin n))
  rw [← id_comp f, ← e₂.symm_comp_self]
  exact e₂.symm.contDiff.contDiffAt.contMDiffAt.comp x
    (contMDiffAt_pi_space.mpr fun i => h _)

end LinearFamily

universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G)
local notation "IF" => (ModelWithCorners.prod (𝓡 4) 𝓘(ℝ, SU2Model))

/-- Coefficients in b of the physical vector with coefficients in a. -/
def actualTransition (a b q : Complement G) : ROp :=
  ((actualCoordinateMap G E b q).comp (actualFrameMap G E a q)).restrictScalars ℝ

theorem actualTransition_on_domain (a b q : Complement G)
    (ha : q ∈ actualDomain G E a) (hb : q ∈ actualDomain G E b) :
    actualTransition G E a b q =
      (((actualCoordinates G E a ⟨q, ha⟩).symm.trans (actualCoordinates G E b ⟨q, hb⟩)).toContinuousLinearEquiv.toContinuousLinearMap).restrictScalars ℝ := by
  apply ContinuousLinearMap.ext
  intro v
  change actualCoordinateMap G E b q (actualFrameMap G E a q v) =
    actualCoordinates G E b ⟨q, hb⟩ ((actualCoordinates G E a ⟨q, ha⟩).symm v)
  rw [actualFrameMap_on_domain G E a ⟨q, ha⟩ v,
    actualCoordinates_on_domain G E b ⟨q, hb⟩]

theorem actualTransition_contMDiffOn (a b : Complement G) :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
      NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
    ContMDiffOn (𝓡 4) 𝓘(ℝ, ROp) ∞ (actualTransition G E a b)
      ((actualDomain G E a : Set (Complement G)) ∩ actualDomain G E b) := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  intro q hq
  apply ContMDiffAt.contMDiffWithinAt
  apply contMDiffAt_actualOperator_of_apply (𝓡 4)
  intro w
  have hframe := ((actualFrameTotal_contMDiffOn G E a) (q, w) hq.1).contMDiffAt
    (((actualDomain G E a).isOpen.preimage continuous_fst).mem_nhds hq.1)
  have hsection : ContMDiffAt (𝓡 4) IF ∞
      (fun r : Complement G =>
        (⟨r, actualFrameMap G E a r w⟩ : TotalSpace SU2Model E.Fiber)) q :=
    hframe.comp q (contMDiffAt_id.prodMk contMDiffAt_const)
  have hcoords := ((actualCoordinatesTotal_contMDiffOn G E b)
    (⟨q, actualFrameMap G E a q w⟩ : TotalSpace SU2Model E.Fiber) hq.2).contMDiffAt
      (((actualDomain G E b).isOpen.preimage
        (FiberBundle.continuous_proj SU2Model E.Fiber)).mem_nhds hq.2)
  exact (hcoords.comp q hsection).snd

/-- A real continuous linear map on the ORIGINAL normalized Frobenius model. -/
def actualEndChange (a b q : Complement G) : Frob →L[ℝ] Frob :=
  actualEndModelRetraction.comp
    (((actualTransition G E a b q).postcomp SU2Model).comp
      (((actualTransition G E b a q).precomp SU2Model).comp actualEndModelInclusion))

theorem actualEndChange_conjugation (a b q : Complement G)
    (ha : q ∈ actualDomain G E a) (hb : q ∈ actualDomain G E b) (T : Frob) :
    actualEndChange G E a b q T =
      actualFrobeniusConjugation
        ((actualCoordinates G E a ⟨q, ha⟩).symm.trans (actualCoordinates G E b ⟨q, hb⟩)) T := by
  have hc : (actualTransition G E a b q).comp
      ((actualEndModelInclusion T).comp (actualTransition G E b a q)) =
      actualEndModelInclusion (actualFrobeniusConjugation
        ((actualCoordinates G E a ⟨q, ha⟩).symm.trans (actualCoordinates G E b ⟨q, hb⟩)) T) := by
    rw [actualTransition_on_domain G E a b q ha hb,
      actualTransition_on_domain G E b a q hb ha]
    ext v
    rfl
  change actualEndModelRetraction ((actualTransition G E a b q).comp
    ((actualEndModelInclusion T).comp (actualTransition G E b a q))) = _
  rw [hc, actualEndModelRetraction_inclusion]

/-- The ORIGINAL skew-traceless model, with literal action recovered on overlap. -/
def actualAdjointChange (a b q : Complement G) : Adj →L[ℝ] Adj :=
  actualAdjointModelRetraction.comp
    (((actualTransition G E a b q).postcomp SU2Model).comp
      (((actualTransition G E b a q).precomp SU2Model).comp
        (ASDAdjoint.AdjointFiber.realEndInclusion SU2Model)))

theorem actualAdjointChange_conjugation (a b q : Complement G)
    (ha : q ∈ actualDomain G E a) (hb : q ∈ actualDomain G E b) (T : Adj) :
    actualAdjointChange G E a b q T =
      actualAdjointConjugation
        ((actualCoordinates G E a ⟨q, ha⟩).symm.trans (actualCoordinates G E b ⟨q, hb⟩)) T := by
  have hc : (actualTransition G E a b q).comp
      ((ASDAdjoint.AdjointFiber.realEndInclusion SU2Model T).comp
        (actualTransition G E b a q)) =
      ASDAdjoint.AdjointFiber.realEndInclusion SU2Model (actualAdjointConjugation
        ((actualCoordinates G E a ⟨q, ha⟩).symm.trans (actualCoordinates G E b ⟨q, hb⟩)) T) := by
    rw [actualTransition_on_domain G E a b q ha hb,
      actualTransition_on_domain G E b a q hb ha]
    ext v
    rfl
  change actualAdjointModelRetraction ((actualTransition G E a b q).comp
    ((ASDAdjoint.AdjointFiber.realEndInclusion SU2Model T).comp
      (actualTransition G E b a q))) = _
  rw [hc, actualAdjointModelRetraction_inclusion]

section ActualSmoothChanges

theorem actualEndChange_contMDiffOn (a b : Complement G) :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
      NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
    ContMDiffOn (𝓡 4) 𝓘(ℝ, Frob →L[ℝ] Frob) ∞ (actualEndChange G E a b)
      ((actualDomain G E a : Set (Complement G)) ∩ actualDomain G E b) := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  have hr := actualTransition_contMDiffOn G E a b
  have hs := (actualTransition_contMDiffOn G E b a).mono
    (show (actualDomain G E a : Set (Complement G)) ∩ actualDomain G E b ⊆
      (actualDomain G E b : Set (Complement G)) ∩ actualDomain G E a from
        fun _ h => ⟨h.2, h.1⟩)
  exact contMDiffOn_const.clm_comp
    ((hr.clm_postcomp (F₁ := SU2Model)).clm_comp
      ((hs.clm_precomp (F₃ := SU2Model)).clm_comp contMDiffOn_const))

/-- Joint regularity in the actual base point and every original End-model vector. -/
theorem actualEndChange_joint_contMDiffOn (a b : Complement G) :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
      NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
    ContMDiffOn ((𝓡 4).prod 𝓘(ℝ, Frob)) 𝓘(ℝ, Frob) ∞
      (fun z : Complement G × Frob => actualEndChange G E a b z.1 z.2)
      (Prod.fst ⁻¹' ((actualDomain G E a : Set (Complement G)) ∩ actualDomain G E b)) := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  exact ((actualEndChange_contMDiffOn G E a b).comp contMDiffOn_fst (fun _ h => h)).clm_apply
    contMDiffOn_snd

theorem actualAdjointChange_contMDiffOn (a b : Complement G) :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
      NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
    ContMDiffOn (𝓡 4) 𝓘(ℝ, Adj →L[ℝ] Adj) ∞ (actualAdjointChange G E a b)
      ((actualDomain G E a : Set (Complement G)) ∩ actualDomain G E b) := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  have hr := actualTransition_contMDiffOn G E a b
  have hs := (actualTransition_contMDiffOn G E b a).mono
    (show (actualDomain G E a : Set (Complement G)) ∩ actualDomain G E b ⊆
      (actualDomain G E b : Set (Complement G)) ∩ actualDomain G E a from
        fun _ h => ⟨h.2, h.1⟩)
  exact contMDiffOn_const.clm_comp
    ((hr.clm_postcomp (F₁ := SU2Model)).clm_comp
      ((hs.clm_precomp (F₃ := SU2Model)).clm_comp contMDiffOn_const))

theorem actualAdjointChange_joint_contMDiffOn (a b : Complement G) :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
      NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
    ContMDiffOn ((𝓡 4).prod 𝓘(ℝ, Adj)) 𝓘(ℝ, Adj) ∞
      (fun z : Complement G × Adj => actualAdjointChange G E a b z.1 z.2)
      (Prod.fst ⁻¹' ((actualDomain G E a : Set (Complement G)) ∩ actualDomain G E b)) := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  exact ((actualAdjointChange_contMDiffOn G E a b).comp contMDiffOn_fst (fun _ h => h)).clm_apply
    contMDiffOn_snd

end ActualSmoothChanges
end KnotHolonomy.ContractRevision20261027.NativeActualEndConjugationTransitions
end
end FixedEndGeometryExactBody03

section FixedEndGeometryExactBody04

/-!
The actual End and adjoint local-coordinate data of the SAME original unitary
cover, on its entire original complement domain. Both directions are literal
unitary conjugation on the original physical fibers. The exact transition
identities bind these maps to the actual joint smooth families already built
in NativeActualEndConjugationTransitions; no transition premise is supplied.

No replacement topology is installed. The actual pretrivializations here
still require continuity on the ORIGINAL fixed induced Hom topology before
promotion to Trivialization and assembly of EndGeometry/Adjoint.Geometry.
This is a concrete construction of that local-coordinate data, not a Geometry
claim or a conditional wrapper accepting a geometric output as an assumption.

UNEXECUTED. Its cover and transition dependencies need their own SOURCE PASS.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Set Function Bundle Topology
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors
open KnotHolonomy.ContractRevision20261026.NativeActualBoundaryAdjointFrame
open KnotHolonomy.ContractRevision20261027.NativeActualComplementUnitaryCover
open KnotHolonomy.ContractRevision20261027.NativeActualEndConjugationTransitions


namespace KnotHolonomy.ContractRevision20261027.NativeActualEndLocalCoordinates

universe u
variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
  (E : FramedSU2Bundle.{u} d G)

section ActualFiberAliases
variable {G}

private abbrev Frob := ASDWeightedGauge.EndModel
private abbrev EndF := ASDWeightedGauge.EndFiber E
private abbrev Adj := ASDAdjoint.AdjointModel
private abbrev AdjF := ASDAdjoint.Fiber E
private abbrev EndTotal := TotalSpace Frob (EndF E)
private abbrev AdjTotal := TotalSpace Adj (AdjF E)

end ActualFiberAliases

/-- Actual physical conjugation, restricted only to real scalars. -/
def actualEndCoordinatesL (a q : ASDGeometry.Complement G) : EndF E q →L[ℝ] Frob := by
  classical
  exact if hq : q ∈ actualDomain G E a then
    ((actualFrobeniusConjugation (actualCoordinates G E a ⟨q, hq⟩)).toContinuousLinearEquiv.toContinuousLinearMap).restrictScalars ℝ
    else 0

def actualEndFrameL (a q : ASDGeometry.Complement G) : Frob →L[ℝ] EndF E q := by
  classical
  exact if hq : q ∈ actualDomain G E a then
    ((actualFrobeniusConjugation (actualCoordinates G E a ⟨q, hq⟩)).symm.toContinuousLinearEquiv.toContinuousLinearMap).restrictScalars ℝ
    else 0

theorem actualEndCoordinates_frame (a q : ASDGeometry.Complement G)
    (hq : q ∈ actualDomain G E a) (T : Frob) :
    actualEndCoordinatesL G E a q (actualEndFrameL G E a q T) = T := by
  simp only [actualEndCoordinatesL, actualEndFrameL, dif_pos hq]
  exact (actualFrobeniusConjugation (actualCoordinates G E a ⟨q, hq⟩)).apply_symm_apply T

theorem actualEndFrame_coordinates (a q : ASDGeometry.Complement G)
    (hq : q ∈ actualDomain G E a) (T : EndF E q) :
    actualEndFrameL G E a q (actualEndCoordinatesL G E a q T) = T := by
  simp only [actualEndCoordinatesL, actualEndFrameL, dif_pos hq]
  exact (actualFrobeniusConjugation (actualCoordinates G E a ⟨q, hq⟩)).symm_apply_apply T

def actualAdjointCoordinatesL (a q : ASDGeometry.Complement G) : AdjF E q →L[ℝ] Adj := by
  classical
  exact if hq : q ∈ actualDomain G E a then
    (actualAdjointConjugation (actualCoordinates G E a ⟨q, hq⟩)).toContinuousLinearEquiv.toContinuousLinearMap
    else 0

def actualAdjointFrameL (a q : ASDGeometry.Complement G) : Adj →L[ℝ] AdjF E q := by
  classical
  exact if hq : q ∈ actualDomain G E a then
    (actualAdjointConjugation (actualCoordinates G E a ⟨q, hq⟩)).symm.toContinuousLinearEquiv.toContinuousLinearMap
    else 0

theorem actualAdjointCoordinates_frame (a q : ASDGeometry.Complement G)
    (hq : q ∈ actualDomain G E a) (T : Adj) :
    actualAdjointCoordinatesL G E a q (actualAdjointFrameL G E a q T) = T := by
  simp only [actualAdjointCoordinatesL, actualAdjointFrameL, dif_pos hq]
  exact (actualAdjointConjugation (actualCoordinates G E a ⟨q, hq⟩)).apply_symm_apply T

theorem actualAdjointFrame_coordinates (a q : ASDGeometry.Complement G)
    (hq : q ∈ actualDomain G E a) (T : AdjF E q) :
    actualAdjointFrameL G E a q (actualAdjointCoordinatesL G E a q T) = T := by
  simp only [actualAdjointCoordinatesL, actualAdjointFrameL, dif_pos hq]
  exact (actualAdjointConjugation (actualCoordinates G E a ⟨q, hq⟩)).symm_apply_apply T

/-- Whole original local unitary domain, with every original End fiber vector. -/
def actualEndPretrivialization (a : ASDGeometry.Complement G) :
    Pretrivialization Frob (TotalSpace.proj : EndTotal E → ASDGeometry.Complement G) where
  toFun p := (p.proj, actualEndCoordinatesL G E a p.proj p.snd)
  invFun p := ⟨p.1, actualEndFrameL G E a p.1 p.2⟩
  source := TotalSpace.proj ⁻¹' (actualDomain G E a : Set (ASDGeometry.Complement G))
  target := (actualDomain G E a : Set (ASDGeometry.Complement G)) ×ˢ univ
  map_source' _ hp := ⟨hp, mem_univ _⟩
  map_target' _ hp := hp.1
  left_inv' := by
    rintro ⟨q, T⟩ hq
    exact congrArg (fun S : EndF E q => (⟨q, S⟩ : EndTotal E))
      (actualEndFrame_coordinates G E a q hq T)
  right_inv' := by
    rintro ⟨q, T⟩ ⟨hq, _⟩
    exact Prod.ext rfl (actualEndCoordinates_frame G E a q hq T)
  open_target := (actualDomain G E a).isOpen.prod isOpen_univ
  baseSet := actualDomain G E a
  open_baseSet := (actualDomain G E a).isOpen
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

/-- The exact original skew-traceless real subspace at every physical point. -/
def actualAdjointPretrivialization (a : ASDGeometry.Complement G) :
    Pretrivialization Adj (TotalSpace.proj : AdjTotal E → ASDGeometry.Complement G) where
  toFun p := (p.proj, actualAdjointCoordinatesL G E a p.proj p.snd)
  invFun p := ⟨p.1, actualAdjointFrameL G E a p.1 p.2⟩
  source := TotalSpace.proj ⁻¹' (actualDomain G E a : Set (ASDGeometry.Complement G))
  target := (actualDomain G E a : Set (ASDGeometry.Complement G)) ×ˢ univ
  map_source' _ hp := ⟨hp, mem_univ _⟩
  map_target' _ hp := hp.1
  left_inv' := by
    rintro ⟨q, T⟩ hq
    exact congrArg (fun S : AdjF E q => (⟨q, S⟩ : AdjTotal E))
      (actualAdjointFrame_coordinates G E a q hq T)
  right_inv' := by
    rintro ⟨q, T⟩ ⟨hq, _⟩
    exact Prod.ext rfl (actualAdjointCoordinates_frame G E a q hq T)
  open_target := (actualDomain G E a).isOpen.prod isOpen_univ
  baseSet := actualDomain G E a
  open_baseSet := (actualDomain G E a).isOpen
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

theorem actualEndPretrivialization_isLinear (a : ASDGeometry.Complement G) :
    (actualEndPretrivialization G E a).IsLinear ℝ where
  linear q _ := {
    map_add := fun T S => (actualEndCoordinatesL G E a q).map_add T S
    map_smul := fun c T => (actualEndCoordinatesL G E a q).map_smul c T }

theorem actualAdjointPretrivialization_isLinear (a : ASDGeometry.Complement G) :
    (actualAdjointPretrivialization G E a).IsLinear ℝ where
  linear q _ := {
    map_add := fun T S => (actualAdjointCoordinatesL G E a q).map_add T S
    map_smul := fun c T => (actualAdjointCoordinatesL G E a q).map_smul c T }

theorem actualEndPretrivialization_symm_apply (a q : ASDGeometry.Complement G)
    (hq : q ∈ actualDomain G E a) (T : Frob) :
    (actualEndPretrivialization G E a).symm q T = actualEndFrameL G E a q T := by
  apply TotalSpace.mk_injective q
  exact (actualEndPretrivialization G E a).mk_symm hq T

theorem actualAdjointPretrivialization_symm_apply (a q : ASDGeometry.Complement G)
    (hq : q ∈ actualDomain G E a) (T : Adj) :
    (actualAdjointPretrivialization G E a).symm q T = actualAdjointFrameL G E a q T := by
  apply TotalSpace.mk_injective q
  exact (actualAdjointPretrivialization G E a).mk_symm hq T

/-- The ACTUAL transition of the constructed physical End coordinates. -/
theorem actualEndPretrivialization_change (a b q : ASDGeometry.Complement G)
    (ha : q ∈ actualDomain G E a) (hb : q ∈ actualDomain G E b) (T : Frob) :
    actualEndChange G E a b q T =
      (actualEndPretrivialization G E b
        ⟨q, (actualEndPretrivialization G E a).symm q T⟩).2 := by
  rw [actualEndPretrivialization_symm_apply G E a q ha T,
    actualEndChange_conjugation G E a b q ha hb T]
  change actualFrobeniusConjugation
      ((actualCoordinates G E a ⟨q, ha⟩).symm.trans (actualCoordinates G E b ⟨q, hb⟩)) T =
    actualEndCoordinatesL G E b q (actualEndFrameL G E a q T)
  simp only [actualEndCoordinatesL, actualEndFrameL, dif_pos ha, dif_pos hb]
  apply ContinuousLinearMap.ext
  intro v
  rfl

/-- The actual adjoint transition uses the SAME physical unitary coordinates. -/
theorem actualAdjointPretrivialization_change (a b q : ASDGeometry.Complement G)
    (ha : q ∈ actualDomain G E a) (hb : q ∈ actualDomain G E b) (T : Adj) :
    actualAdjointChange G E a b q T =
      (actualAdjointPretrivialization G E b
        ⟨q, (actualAdjointPretrivialization G E a).symm q T⟩).2 := by
  rw [actualAdjointPretrivialization_symm_apply G E a q ha T,
    actualAdjointChange_conjugation G E a b q ha hb T]
  change actualAdjointConjugation
      ((actualCoordinates G E a ⟨q, ha⟩).symm.trans (actualCoordinates G E b ⟨q, hb⟩)) T =
    actualAdjointCoordinatesL G E b q (actualAdjointFrameL G E a q T)
  simp only [actualAdjointCoordinatesL, actualAdjointFrameL, dif_pos ha, dif_pos hb]
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro v
  rfl

theorem actualEndPretrivialization_base_self (a : ASDGeometry.Complement G) :
    a ∈ (actualEndPretrivialization G E a).baseSet := actualDomain_self G E a

theorem actualAdjointPretrivialization_base_self (a : ASDGeometry.Complement G) :
    a ∈ (actualAdjointPretrivialization G E a).baseSet := actualDomain_self G E a

end KnotHolonomy.ContractRevision20261027.NativeActualEndLocalCoordinates
end
end FixedEndGeometryExactBody04

section FixedEndGeometryExactBody05

/-!
Actual local unitary conjugation charts on the ORIGINAL End and adjoint total
topologies. Continuity is proved from the actual joint coordinate/frame maps
of the SAME original complement unitary cover, and the actual action of the
original Hom bundle. Finite-dimensional operator evaluation detects continuity;
it neither replaces the Frobenius norm nor supplies a geometric assumption.

The domains are the entire original local unitary domains. No new topology is
installed and no continuity premise is added. These are actual Trivializations;
their vector/smooth atlas and inclusion_smooth are the next separate obligations.

UNEXECUTED: all imported candidate owners require actual SOURCE PASS first.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Set Function Filter Topology Bundle Manifold
open scoped Manifold ContDiff Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDSectors
open KnotHolonomy.ContractRevision20261026
open KnotHolonomy.ContractRevision20261027
open NativeActualComplementUnitaryCover NativeActualBoundaryAdjointFrame
open NativeActualEndConjugationTransitions NativeActualEndLocalCoordinates
open NativeActualFixedEndTopology


namespace KnotHolonomy.ContractRevision20261027.NativeActualFixedEndCharts

universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G)

section ActualFiberAliases
variable {G}

private abbrev Frob := ASDWeightedGauge.EndModel
private abbrev EndF := ASDWeightedGauge.EndFiber E
private abbrev EndTotal := TotalSpace Frob (EndF E)
private abbrev Adj := ASDAdjoint.AdjointModel
private abbrev AdjF := ASDAdjoint.Fiber E
private abbrev AdjTotal := TotalSpace Adj (AdjF E)
private abbrev HomTotal := TotalSpace ASDAdjoint.EndModel (ASDAdjoint.EndFiber E)
private abbrev VTotal := TotalSpace SU2Model E.Fiber
private abbrev ROp := SU2Model →L[ℝ] SU2Model

end ActualFiberAliases

private theorem endProj_continuous : Continuous (fun p : EndTotal E => p.proj) :=
  (FiberBundle.continuous_proj ASDAdjoint.EndModel (ASDAdjoint.EndFiber E)).comp
    (actualEndTotalHomeomorph E).continuous_toFun

private theorem adjProj_continuous : Continuous (fun p : AdjTotal E => p.proj) :=
  (endProj_continuous G E).comp (actualAdjointToEnd_isInducing E).continuous

private theorem frame_continuousAt (a : Complement G) (z : Complement G × SU2Model)
    (hz : z.1 ∈ actualDomain G E a) :
    ContinuousAt (fun r : Complement G × SU2Model =>
      (⟨r.1, actualFrameMap G E a r.1 r.2⟩ : VTotal E)) z := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  exact
    ((actualFrameTotal_contMDiffOn G E a).continuousOn z hz).continuousAt
      (((actualDomain G E a).isOpen.preimage continuous_fst).mem_nhds hz)

private theorem coordinates_continuousAt (a : Complement G) (p : VTotal E)
    (hp : p.proj ∈ actualDomain G E a) :
    ContinuousAt (fun r : VTotal E =>
      (r.proj, actualCoordinateMap G E a r.proj r.snd)) p := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  exact
    ((actualCoordinatesTotal_contMDiffOn G E a).continuousOn p hp).continuousAt
      (((actualDomain G E a).isOpen.preimage
        (FiberBundle.continuous_proj SU2Model E.Fiber)).mem_nhds hp)

private theorem endCoordinates_operator (a q : Complement G)
    (hq : q ∈ actualDomain G E a) (T : EndF E q) (w : SU2Model) :
    ASDAdjoint.FrobeniusEnd.toEnd SU2Model (actualEndCoordinatesL G E a q T) w =
      actualCoordinateMap G E a q
        (ASDAdjoint.FrobeniusEnd.toEnd (E.Fiber q) T (actualFrameMap G E a q w)) := by
  rw [actualFrameMap_on_domain G E a ⟨q, hq⟩ w,
    actualCoordinates_on_domain G E a ⟨q, hq⟩]
  simp only [actualEndCoordinatesL, dif_pos hq]
  rfl

private theorem endFrame_operator (a q : Complement G)
    (hq : q ∈ actualDomain G E a) (T : Frob) (v : E.Fiber q) :
    ASDAdjoint.FrobeniusEnd.toEnd (E.Fiber q) (actualEndFrameL G E a q T) v =
      actualFrameMap G E a q
        (ASDAdjoint.FrobeniusEnd.toEnd SU2Model T (actualCoordinateMap G E a q v)) := by
  rw [actualCoordinates_on_domain G E a ⟨q, hq⟩ v,
    actualFrameMap_on_domain G E a ⟨q, hq⟩]
  simp only [actualEndFrameL, dif_pos hq]
  rfl

/-- Actual joint continuity of the literal unitary End coordinates on the
fixed original Hom-induced topology. -/
theorem actualEndCoordinates_continuousOn (a : Complement G) :
    ContinuousOn (actualEndPretrivialization G E a)
      (TotalSpace.proj ⁻¹' (actualDomain G E a : Set (Complement G))) := by
  intro p hp
  have hbase := (endProj_continuous G E).continuousAt (x := p)
  have hop : ContinuousAt
      (fun r : EndTotal E => actualEndModelInclusion
        (actualEndCoordinatesL G E a r.proj r.snd)) p := by
    apply continuousAt_clm_apply.mpr
    intro w
    have hframe : ContinuousAt (fun r : EndTotal E =>
        (⟨r.proj, actualFrameMap G E a r.proj w⟩ : VTotal E)) p :=
      (frame_continuousAt G E a (p.proj, w) hp).comp_of_eq
        (hbase.prodMk (continuousAt_const (y := w))) rfl
    have haction :=
      (actualEndTotalHomeomorph E).continuous_toFun.continuousAt.clm_bundle_apply hframe
    have hcoord := (coordinates_continuousAt G E a
      (⟨p.proj, ASDAdjoint.FrobeniusEnd.toEnd (E.Fiber p.proj) p.snd
        (actualFrameMap G E a p.proj w)⟩ : VTotal E) hp).comp_of_eq haction rfl
    apply hcoord.snd.congr_of_eventuallyEq
    filter_upwards [hbase ((actualDomain G E a).isOpen.mem_nhds hp)] with r hr
    exact endCoordinates_operator G E a r.proj hr r.snd w
  have hcoeff : ContinuousAt
      (fun r : EndTotal E => actualEndCoordinatesL G E a r.proj r.snd) p := by
    have h := actualEndModelRetraction.continuous.continuousAt.comp hop
    simpa only [Function.comp_def, actualEndModelRetraction_inclusion] using h
  exact (hbase.prodMk hcoeff).continuousWithinAt

/-- Actual joint continuity of the inverse unitary End coordinates, detected
in the ORIGINAL complex Hom bundle, for every original model vector. -/
theorem actualEndFrame_continuousOn (a : Complement G) :
    ContinuousOn (fun z : Complement G × Frob =>
      (⟨z.1, actualEndFrameL G E a z.1 z.2⟩ : EndTotal E))
      (Prod.fst ⁻¹' (actualDomain G E a : Set (Complement G))) := by
  intro z hz
  apply ContinuousAt.continuousWithinAt
  apply (actualEndTotalEquiv_isInducing E).continuousAt_iff.mpr
  change ContinuousAt (fun r : Complement G × Frob =>
    (⟨r.1, ASDAdjoint.FrobeniusEnd.toEnd (E.Fiber r.1)
      (actualEndFrameL G E a r.1 r.2)⟩ : HomTotal E)) z
  rw [continuousAt_hom_bundle]
  refine ⟨continuousAt_fst, ?_⟩
  apply continuousAt_clm_apply.mpr
  intro w
  let e := trivializationAt SU2Model E.Fiber z.1
  have he : z.1 ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  have hs : ContinuousAt (fun r : Complement G × Frob =>
      (⟨r.1, e.symmL ℂ r.1 w⟩ : VTotal E)) z := by
    have h := (e.continuousAt_symm_prodMk_left (v := w) he).comp continuousAt_fst
    apply h.congr_of_eventuallyEq
    filter_upwards [continuousAt_fst (e.open_baseSet.mem_nhds he)] with r hr
    rw [e.symmL_apply hr w]
    exact e.mk_symm hr w
  have hu := (coordinates_continuousAt G E a
    (⟨z.1, e.symmL ℂ z.1 w⟩ : VTotal E) hz).comp_of_eq hs rfl
  have hT : ContinuousAt (fun r : Complement G × Frob =>
      ASDAdjoint.FrobeniusEnd.toEnd SU2Model r.2) z :=
    (ASDAdjoint.FrobeniusEnd.operatorEquiv SU2Model).continuous.continuousAt.comp
      continuousAt_snd
  have hvalue := hT.clm_apply hu.snd
  have hframe := (frame_continuousAt G E a
    (z.1, ASDAdjoint.FrobeniusEnd.toEnd SU2Model z.2
      (actualCoordinateMap G E a z.1 (e.symmL ℂ z.1 w))) hz).comp_of_eq
        (continuousAt_fst.prodMk hvalue) rfl
  have hcoord := (e.continuousAt (e.mem_source.mpr he)).comp_of_eq hframe rfl
  apply hcoord.snd.congr_of_eventuallyEq
  filter_upwards [continuousAt_fst ((actualDomain G E a).isOpen.mem_nhds hz),
    continuousAt_fst (e.open_baseSet.mem_nhds he)] with r hr hre
  change e.continuousLinearMapAt ℂ r.1
      (ASDAdjoint.FrobeniusEnd.toEnd (E.Fiber r.1) (actualEndFrameL G E a r.1 r.2)
        (e.symmL ℂ r.1 w)) =
    (e (⟨r.1, actualFrameMap G E a r.1
      (ASDAdjoint.FrobeniusEnd.toEnd SU2Model r.2
        (actualCoordinateMap G E a r.1 (e.symmL ℂ r.1 w)))⟩ : VTotal E)).2
  have hr' : r.1 ∈ actualDomain G E a := hr
  have hre' : r.1 ∈ e.baseSet := hre
  rw [endFrame_operator G E a r.1 hr' r.2,
    Trivialization.continuousLinearMapAt_apply_of_mem ℂ e hre']

/-- The original adjoint model has its original subspace topology. -/
theorem actualAdjointCoordinates_continuousOn (a : Complement G) :
    ContinuousOn (actualAdjointPretrivialization G E a)
      (TotalSpace.proj ⁻¹' (actualDomain G E a : Set (Complement G))) := by
  intro p hp
  have hbase := (adjProj_continuous G E).continuousAt (x := p)
  have hi := (actualAdjointToEnd_isInducing E).continuous.continuousAt (x := p)
  have hEnd := ((actualEndCoordinates_continuousOn G E a)
    (actualAdjointToEnd E p) hp).continuousAt
      (((actualDomain G E a).isOpen.preimage (endProj_continuous G E)).mem_nhds hp)
  have hval := (hEnd.comp_of_eq hi rfl).snd
  have hcoeff : ContinuousAt
      (fun r : AdjTotal E => actualAdjointCoordinatesL G E a r.proj r.snd) p := by
    apply IsInducing.subtypeVal.continuousAt_iff.mpr
    apply hval.congr_of_eventuallyEq
    filter_upwards [hbase ((actualDomain G E a).isOpen.mem_nhds hp)] with r hr
    change (actualAdjointCoordinatesL G E a r.proj r.snd).val =
      actualEndCoordinatesL G E a r.proj r.snd.val
    have hr' : r.proj ∈ actualDomain G E a := hr
    simp only [actualAdjointCoordinatesL, actualEndCoordinatesL, dif_pos hr']
    rfl
  exact (hbase.prodMk hcoeff).continuousWithinAt

/-- The inverse adjoint chart is continuous in its fixed Hom-induced topology. -/
theorem actualAdjointFrame_continuousOn (a : Complement G) :
    ContinuousOn (fun z : Complement G × Adj =>
      (⟨z.1, actualAdjointFrameL G E a z.1 z.2⟩ : AdjTotal E))
      (Prod.fst ⁻¹' (actualDomain G E a : Set (Complement G))) := by
  intro z hz
  apply ContinuousAt.continuousWithinAt
  apply (actualAdjointToEnd_isInducing E).continuousAt_iff.mpr
  have hmap : ContinuousAt (fun r : Complement G × Adj => (r.1, r.2.val)) z :=
    continuousAt_fst.prodMk (continuous_subtype_val.continuousAt.comp continuousAt_snd)
  have hEnd := ((actualEndFrame_continuousOn G E a) (z.1, z.2.val) hz).continuousAt
    (((actualDomain G E a).isOpen.preimage continuous_fst).mem_nhds hz)
  apply (hEnd.comp_of_eq hmap rfl).congr_of_eventuallyEq
  filter_upwards [continuousAt_fst ((actualDomain G E a).isOpen.mem_nhds hz)] with r hr
  change (⟨r.1, (actualAdjointFrameL G E a r.1 r.2).val⟩ : EndTotal E) =
    ⟨r.1, actualEndFrameL G E a r.1 r.2.val⟩
  have hr' : r.1 ∈ actualDomain G E a := hr
  simp only [actualAdjointFrameL, actualEndFrameL, dif_pos hr']
  rfl

/-- The actual full-domain unitary End chart on the predetermined total topology. -/
def actualEndTrivialization (a : Complement G) :
    Trivialization Frob (TotalSpace.proj : EndTotal E → Complement G) :=
  { actualEndPretrivialization G E a with
    open_source := (actualDomain G E a).isOpen.preimage (endProj_continuous G E)
    continuousOn_toFun := actualEndCoordinates_continuousOn G E a
    continuousOn_invFun := by
      exact (actualEndFrame_continuousOn G E a).mono (fun _ h => h.1) }

/-- The actual full-domain unitary adjoint chart on the same fixed Hom-induced topology. -/
def actualAdjointTrivialization (a : Complement G) :
    Trivialization Adj (TotalSpace.proj : AdjTotal E → Complement G) :=
  { actualAdjointPretrivialization G E a with
    open_source := (actualDomain G E a).isOpen.preimage (adjProj_continuous G E)
    continuousOn_toFun := actualAdjointCoordinates_continuousOn G E a
    continuousOn_invFun := by
      exact (actualAdjointFrame_continuousOn G E a).mono (fun _ h => h.1) }

end KnotHolonomy.ContractRevision20261027.NativeActualFixedEndCharts
end
end FixedEndGeometryExactBody05

section FixedEndGeometryExactBody06

/-!
The actual EndGeometry and Adjoint.Geometry of the SAME original E, using the
full local unitary cover restricted to the original complement. The topology
on each total space remains the predetermined induced Hom topology.

The atlas consists of the actual continuous charts constructed in FixedEndCharts.
Its smooth changes are the literal actual conjugations already constructed in17.
The required smooth inclusion into the ORIGINAL real Hom bundle is proved by
actual joint frame/coordinate composition and finite-dimensional evaluation.
No Geometry, frame, regularity, connection or output equation is an input.

These geometry structures do not supply native commutator derivatives, joint
Raw, weighted transport, full Thom--Euler, or the full03.06/6--10 contract.
UNEXECUTED. All imported candidate owners require their actual SOURCE gates.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Set Function Filter Topology Bundle Manifold
open scoped Manifold ContDiff Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDSectors
open KnotHolonomy.ContractRevision20261026
open KnotHolonomy.ContractRevision20261027
open NativeActualComplementUnitaryCover NativeActualBoundaryAdjointFrame
open NativeActualEndConjugationTransitions NativeActualEndLocalCoordinates
open NativeActualFixedEndTopology NativeActualFixedEndCharts


namespace KnotHolonomy.ContractRevision20261027.NativeActualEndAdjointGeometry

universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G)

section ActualFiberAliases
variable {G}

private abbrev Frob := ASDWeightedGauge.EndModel
private abbrev EndF := ASDWeightedGauge.EndFiber E
private abbrev EndTotal := TotalSpace Frob (EndF E)
private abbrev Adj := ASDAdjoint.AdjointModel
private abbrev AdjF := ASDAdjoint.Fiber E
private abbrev AdjTotal := TotalSpace Adj (AdjF E)
private abbrev VTotal := TotalSpace SU2Model E.Fiber
private abbrev ROp := SU2Model →L[ℝ] SU2Model

end ActualFiberAliases
private abbrev RealHomTotal :=
  TotalSpace ROp (fun q : Complement G => E.Fiber q →L[ℝ] E.Fiber q)

private instance endChart_linear (a : Complement G) :
    (actualEndTrivialization G E a).IsLinear ℝ :=
  ⟨(actualEndPretrivialization_isLinear G E a).linear⟩

private instance adjointChart_linear (a : Complement G) :
    (actualAdjointTrivialization G E a).IsLinear ℝ :=
  ⟨(actualAdjointPretrivialization_isLinear G E a).linear⟩

/-- The original fixed End total topology with actual unitary local charts. -/
def actualEndFiberBundle : FiberBundle Frob (EndF E) where
  totalSpaceMk_isInducing' := actualEndFiberMk_isInducing E
  trivializationAtlas' := range (actualEndTrivialization G E)
  trivializationAt' := actualEndTrivialization G E
  mem_baseSet_trivializationAt' := actualEndPretrivialization_base_self G E
  trivialization_mem_atlas' a := ⟨a, rfl⟩

local instance : FiberBundle Frob (EndF E) := actualEndFiberBundle G E

private instance endChart_mem (a : Complement G) :
    MemTrivializationAtlas (actualEndTrivialization G E a) := ⟨⟨a, rfl⟩⟩

private theorem endChange_eq (a b q : Complement G)
    (hq : q ∈ (actualDomain G E a : Set (Complement G)) ∩ actualDomain G E b) :
    ((actualEndTrivialization G E a).coordChangeL ℝ
      (actualEndTrivialization G E b) q : Frob →L[ℝ] Frob) =
        actualEndChange G E a b q := by
  apply ContinuousLinearMap.ext
  intro T
  have hq' : q ∈ (actualEndTrivialization G E a).baseSet ∩
      (actualEndTrivialization G E b).baseSet := hq
  exact (Trivialization.coordChangeL_apply (R := ℝ)
    (actualEndTrivialization G E a) (actualEndTrivialization G E b) hq' T).trans
      (actualEndPretrivialization_change G E a b q hq.1 hq.2 T).symm

def actualEndVectorBundle : VectorBundle ℝ Frob (EndF E) where
  trivialization_linear' := by
    intro e he
    rcases he.out with ⟨a, rfl⟩
    infer_instance
  continuousOn_coordChange' := by
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
      NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
    intro e e' he he'
    rcases he.out with ⟨a, rfl⟩
    rcases he'.out with ⟨b, rfl⟩
    exact (actualEndChange_contMDiffOn G E a b).continuousOn.congr
      (fun q hq => endChange_eq G E a b q hq)

local instance : VectorBundle ℝ Frob (EndF E) := actualEndVectorBundle G E

def actualEndSmoothBundle :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiffVectorBundle ∞ Frob (EndF E) (𝓡 4) := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  exact {
    contMDiffOn_coordChangeL := by
      intro e e' he he'
      rcases he.out with ⟨a, rfl⟩
      rcases he'.out with ⟨b, rfl⟩
      exact (actualEndChange_contMDiffOn G E a b).congr
        (fun q hq => endChange_eq G E a b q hq)
  }

local instance :
  letI := G.ambientCharts
  letI := G.ambientManifold
  ContMDiffVectorBundle ∞ Frob (EndF E) (𝓡 4) := actualEndSmoothBundle G E

/-- The original fixed adjoint total topology and the SAME unitary local cover. -/
def actualAdjointFiberBundle : FiberBundle Adj (AdjF E) where
  totalSpaceMk_isInducing' := actualAdjointFiberMk_isInducing E
  trivializationAtlas' := range (actualAdjointTrivialization G E)
  trivializationAt' := actualAdjointTrivialization G E
  mem_baseSet_trivializationAt' := actualAdjointPretrivialization_base_self G E
  trivialization_mem_atlas' a := ⟨a, rfl⟩

local instance : FiberBundle Adj (AdjF E) := actualAdjointFiberBundle G E

private instance adjointChart_mem (a : Complement G) :
    MemTrivializationAtlas (actualAdjointTrivialization G E a) := ⟨⟨a, rfl⟩⟩

private theorem adjointChange_eq (a b q : Complement G)
    (hq : q ∈ (actualDomain G E a : Set (Complement G)) ∩ actualDomain G E b) :
    ((actualAdjointTrivialization G E a).coordChangeL ℝ
      (actualAdjointTrivialization G E b) q : Adj →L[ℝ] Adj) =
        actualAdjointChange G E a b q := by
  apply ContinuousLinearMap.ext
  intro T
  have hq' : q ∈ (actualAdjointTrivialization G E a).baseSet ∩
      (actualAdjointTrivialization G E b).baseSet := hq
  exact (Trivialization.coordChangeL_apply (R := ℝ)
    (actualAdjointTrivialization G E a) (actualAdjointTrivialization G E b) hq' T).trans
      (actualAdjointPretrivialization_change G E a b q hq.1 hq.2 T).symm

def actualAdjointVectorBundle : VectorBundle ℝ Adj (AdjF E) where
  trivialization_linear' := by
    intro e he
    rcases he.out with ⟨a, rfl⟩
    infer_instance
  continuousOn_coordChange' := by
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
      NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
    intro e e' he he'
    rcases he.out with ⟨a, rfl⟩
    rcases he'.out with ⟨b, rfl⟩
    exact (actualAdjointChange_contMDiffOn G E a b).continuousOn.congr
      (fun q hq => adjointChange_eq G E a b q hq)

local instance : VectorBundle ℝ Adj (AdjF E) := actualAdjointVectorBundle G E

def actualAdjointSmoothBundle :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiffVectorBundle ∞ Adj (AdjF E) (𝓡 4) := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  exact {
    contMDiffOn_coordChangeL := by
      intro e e' he he'
      rcases he.out with ⟨a, rfl⟩
      rcases he'.out with ⟨b, rfl⟩
      exact (actualAdjointChange_contMDiffOn G E a b).congr
        (fun q hq => adjointChange_eq G E a b q hq)
  }

local instance :
  letI := G.ambientCharts
  letI := G.ambientManifold
  ContMDiffVectorBundle ∞ Adj (AdjF E) (𝓡 4) := actualAdjointSmoothBundle G E

private theorem actualEndAction_in_coordinates (a q : Complement G)
    (hq : q ∈ actualDomain G E a) (T : EndF E q) (v : E.Fiber q) :
    ASDAdjoint.FrobeniusEnd.toEnd (E.Fiber q) T v =
      actualFrameMap G E a q
        (ASDAdjoint.FrobeniusEnd.toEnd SU2Model (actualEndCoordinatesL G E a q T)
          (actualCoordinateMap G E a q v)) := by
  rw [actualCoordinates_on_domain G E a ⟨q, hq⟩ v,
    actualFrameMap_on_domain G E a ⟨q, hq⟩]
  simp only [actualEndCoordinatesL, dif_pos hq]
  change ASDAdjoint.FrobeniusEnd.toEnd (E.Fiber q) T v =
    (actualCoordinates G E a ⟨q, hq⟩).symm
      ((actualCoordinates G E a ⟨q, hq⟩)
        (ASDAdjoint.FrobeniusEnd.toEnd (E.Fiber q) T
          ((actualCoordinates G E a ⟨q, hq⟩).symm
            ((actualCoordinates G E a ⟨q, hq⟩) v))))
  rw [LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply]

/-- Joint smoothness of the literal action inclusion into the ORIGINAL real
Hom bundle, with the original underlying E and its smooth dictionaries. -/
theorem actualEndInclusion_smooth :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
      NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
    ContMDiff ((𝓡 4).prod 𝓘(ℝ, Frob)) ((𝓡 4).prod 𝓘(ℝ, ROp)) ∞
      (fun p : EndTotal E =>
        (⟨p.proj, (ASDAdjoint.FrobeniusEnd.toEnd (E.Fiber p.proj) p.snd).restrictScalars ℝ⟩ :
          RealHomTotal G E)) := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  intro p
  rw [contMDiffAt_hom_bundle]
  have hbase : ContMDiffAt ((𝓡 4).prod 𝓘(ℝ, Frob)) (𝓡 4) ∞
      (fun r : EndTotal E => r.proj) p := (contMDiff_proj (EndF E)).contMDiffAt
  refine ⟨hbase, ?_⟩
  let a := p.proj
  let e := trivializationAt SU2Model E.Fiber a
  let eEnd := actualEndTrivialization G E a
  have he : a ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  have ha : a ∈ actualDomain G E a := actualDomain_self G E a
  have hmodel := ((eEnd.contMDiffAt_iff
    (IM := (𝓡 4).prod 𝓘(ℝ, Frob)) (IB := 𝓡 4) (n := ∞)
    (f := id) (x₀ := p) (eEnd.mem_source.mpr ha)).mp contMDiffAt_id).2
  apply KnotHolonomy.Dots.Development.GaugeGeometry.contMDiffAt_clm_apply_iff.mpr
  intro w
  have hs : ContMDiffAt ((𝓡 4).prod 𝓘(ℝ, Frob))
      ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun r : EndTotal E => (⟨r.proj, e.symmL ℝ r.proj w⟩ : VTotal E)) p := by
    have h := ((e.contMDiffOn_symm (IB := 𝓡 4) (n := ∞))
      (a, w) (e.mem_target.mpr he)).contMDiffAt
        (e.open_target.mem_nhds (e.mem_target.mpr he))
    apply (h.comp p (hbase.prodMk contMDiffAt_const)).congr_of_eventuallyEq
    filter_upwards [hbase.continuousAt (e.open_baseSet.mem_nhds he)] with r hr
    rw [e.symmL_apply hr w]
    exact e.mk_symm hr w
  have hu := (((actualCoordinatesTotal_contMDiffOn G E a)
    (⟨a, e.symmL ℝ a w⟩ : VTotal E) ha).contMDiffAt
      (((actualDomain G E a).isOpen.preimage
        (FiberBundle.continuous_proj SU2Model E.Fiber)).mem_nhds ha)).comp p hs
  have hT := actualEndModelInclusion.contDiff.contDiffAt.contMDiffAt.comp p hmodel
  have hvalue := hT.clm_apply hu.snd
  have hframe := (((actualFrameTotal_contMDiffOn G E a)
    (a, actualEndModelInclusion (eEnd p).2
      (actualCoordinateMap G E a a (e.symmL ℝ a w))) ha).contMDiffAt
        (((actualDomain G E a).isOpen.preimage continuous_fst).mem_nhds ha)).comp p
          (hbase.prodMk hvalue)
  have hcoord := ((e.contMDiffAt_iff
    (IM := (𝓡 4).prod 𝓘(ℝ, SU2Model)) (IB := 𝓡 4) (n := ∞)
    (f := id) (x₀ := (⟨a, actualFrameMap G E a a
      (actualEndModelInclusion (eEnd p).2
        (actualCoordinateMap G E a a (e.symmL ℝ a w)))⟩ : VTotal E))
    (e.mem_source.mpr he)).mp contMDiffAt_id).2
  apply (hcoord.comp p hframe).congr_of_eventuallyEq
  filter_upwards [hbase.continuousAt ((actualDomain G E a).isOpen.mem_nhds ha),
    hbase.continuousAt (e.open_baseSet.mem_nhds he)] with r hr hre
  have hr' : r.proj ∈ actualDomain G E a := hr
  have hre' : r.proj ∈ e.baseSet := hre
  dsimp only [Function.comp_def, Function.id_def, ContinuousLinearMap.inCoordinates,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    eEnd, actualEndTrivialization, actualEndPretrivialization]
  change e.continuousLinearMapAt ℝ r.proj
      (ASDAdjoint.FrobeniusEnd.toEnd (E.Fiber r.proj) r.snd (e.symmL ℝ r.proj w)) =
    (e (⟨r.proj, actualFrameMap G E a r.proj
      (ASDAdjoint.FrobeniusEnd.toEnd SU2Model
        (actualEndCoordinatesL G E a r.proj r.snd)
        (actualCoordinateMap G E a r.proj (e.symmL ℝ r.proj w)))⟩ : VTotal E)).2
  rw [actualEndAction_in_coordinates G E a r.proj hr' r.snd,
    Trivialization.continuousLinearMapAt_apply_of_mem ℝ e hre']

/-- The original adjoint subspace inclusion is jointly smooth in the same
actual charts, before composing with the original Hom action inclusion. -/
theorem actualAdjointToEnd_smooth :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
      NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
    ContMDiff ((𝓡 4).prod 𝓘(ℝ, Adj)) ((𝓡 4).prod 𝓘(ℝ, Frob)) ∞
      (actualAdjointToEnd E) := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  intro p
  let a := p.proj
  let eEnd := actualEndTrivialization G E a
  let eAdj := actualAdjointTrivialization G E a
  have ha : a ∈ actualDomain G E a := actualDomain_self G E a
  have hb : ContMDiffAt ((𝓡 4).prod 𝓘(ℝ, Adj)) (𝓡 4) ∞
      (fun r : AdjTotal E => r.proj) p := (contMDiff_proj (AdjF E)).contMDiffAt
  apply (eEnd.contMDiffAt_iff (IM := (𝓡 4).prod 𝓘(ℝ, Adj))
    (IB := 𝓡 4) (n := ∞) (f := actualAdjointToEnd E) (x₀ := p)
    (eEnd.mem_source.mpr ha)).mpr
  refine ⟨hb, ?_⟩
  have hc := ((eAdj.contMDiffAt_iff (IM := (𝓡 4).prod 𝓘(ℝ, Adj))
    (IB := 𝓡 4) (n := ∞) (f := id) (x₀ := p)
    (eAdj.mem_source.mpr ha)).mp contMDiffAt_id).2
  have h := (ASDAdjoint.adjointSubmodule SU2Model).subtypeL.contDiff.contDiffAt.contMDiffAt.comp p hc
  apply h.congr_of_eventuallyEq
  filter_upwards [hb.continuousAt ((actualDomain G E a).isOpen.mem_nhds ha)] with r hr
  change actualEndCoordinatesL G E a r.proj r.snd.val =
    (actualAdjointCoordinatesL G E a r.proj r.snd).val
  have hr' : r.proj ∈ actualDomain G E a := hr
  simp only [actualEndCoordinatesL, actualAdjointCoordinatesL, dif_pos hr']
  rfl

/-- Actual native End geometry of E; no geometry or regularity premise. -/
def actualEndGeometry : ASDWeightedGauge.EndGeometry E := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  exact {
    fiberBundle := actualEndFiberBundle G E
    vectorBundle := actualEndVectorBundle G E
    smoothBundle := actualEndSmoothBundle G E
    inclusion_smooth := actualEndInclusion_smooth G E
    unitaryFrame a q hq := actualCoordinates G E a ⟨q, hq⟩
    frame_conjugation := by
      intro a q hq T
      change ASDAdjoint.FrobeniusEnd.toEnd SU2Model (actualEndCoordinatesL G E a q T) = _
      have hq' : q ∈ actualDomain G E a := hq
      simp only [actualEndCoordinatesL, dif_pos hq']
      rfl
  }

/-- Actual native adjoint geometry, using the SAME original E and unitary cover. -/
def actualAdjointGeometry : ASDAdjoint.Geometry E := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  exact {
    fiberBundle := actualAdjointFiberBundle G E
    vectorBundle := actualAdjointVectorBundle G E
    smoothBundle := actualAdjointSmoothBundle G E
    inclusion_smooth := (actualEndInclusion_smooth G E).comp (actualAdjointToEnd_smooth G E)
    unitaryFrame a q hq := actualCoordinates G E a ⟨q, hq⟩
    frame_conjugation := by
      intro a q hq T
      change ASDAdjoint.AdjointFiber.toEnd SU2Model (actualAdjointCoordinatesL G E a q T) = _
      have hq' : q ∈ actualDomain G E a := hq
      simp only [actualAdjointCoordinatesL, dif_pos hq']
      rfl
  }

end KnotHolonomy.ContractRevision20261027.NativeActualEndAdjointGeometry
end
end FixedEndGeometryExactBody06

