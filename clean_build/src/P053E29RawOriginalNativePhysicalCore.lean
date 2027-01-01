import P053OriginalRegularNativeLift
import KnotHolonomy.P002I02.OriginalActualQuotients

/-! Physical reconstruction from the literal original full-native tensor
family. Only the actual original coloured arrows are used; positive
orientation of every arrow is not assumed. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 4096
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.P002I02
open KnotHolonomy.ContractRevision20261117.SourceForward0306
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega)

abbrev OriginalCore (r : ℕ)
    (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) r) :=
  NativeCompactCore.Core (originalNativeAtlas S)
    (fun i => NativeOrdered 4 r (OriginalNativeColour S i)) R.toNativeLinearTransport

def regularCenter (q : ASDGeometry.Complement S.completion) : Model 4 :=
  chartAt (Model 4) q q

theorem regularCenter_mem (q : ASDGeometry.Complement S.completion) :
    regularCenter S q ∈ originalRegularDomain S q := by
  refine ⟨(chartAt (Model 4) q).map_source (mem_chart_source _ q), ?_⟩
  change originalRegularPoint S q (chartAt (Model 4) q q) ∈ originalRegularFrameBase S q
  rw [originalRegularPoint_self]
  exact originalRegularFrameBase_self S q

def regularCenterLift (q : ASDGeometry.Complement S.completion) :
    OriginalNativeOffAxis S (Sum.inr q) :=
  ⟨regularCenter S q, regularCenter_mem S q,
    (originalRegularPoint S q (regularCenter S q)).property⟩

theorem regularCenter_point (q : ASDGeometry.Complement S.completion) :
    originalNativePoint S (Sum.inr q) (regularCenterLift S q) = q :=
  originalRegularPoint_self S q

/-- The actual regular projection derivative, bundled with its proved
inverse; no replacement tangent frame is introduced. -/
def regularTangentEquiv (q : ASDGeometry.Complement S.completion)
    (x : Model 4) (hx : x ∈ originalRegularDomain S q) :
    Model 4 ≃L[ℝ] TangentSpace (𝓡 4) (originalRegularPoint S q x) :=
  (LinearEquiv.ofBijective (originalPreferredChartTangentMap S q x).toLinearMap
    ⟨originalPreferredChartTangentMap_injective S q x (by simpa [extChartAt] using hx.1),
      (LinearMap.injective_iff_surjective).mp
        (originalPreferredChartTangentMap_injective S q x (by simpa [extChartAt] using hx.1))⟩).toContinuousLinearEquiv

@[simp] theorem regularTangentEquiv_apply (q : ASDGeometry.Complement S.completion)
    (x : Model 4) (hx : x ∈ originalRegularDomain S q) (v : Model 4) :
    regularTangentEquiv S q x hx v = originalPreferredChartTangentMap S q x v := rfl

/-- The same original colour frame at the chosen regular lift, transported
back to its equal original physical point. -/
def centerFrame (q : ASDGeometry.Complement S.completion) :
    ASDAdjoint.Fiber S.bundle q ≃L[ℝ] ASDAdjoint.AdjointModel :=
  (originalAdjointFibreCast S (regularCenter_point S q).symm).toContinuousLinearEquiv.trans
    (originalNativeFrame S (Sum.inr q) (regularCenterLift S q))

variable {r : ℕ}
variable (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
  (originalNativeAdjoint S) r)

/-- Canonical physical tensor obtained from an actual compatible full
native family. Its fibre is the original adjoint fibre at the same point. -/
def physicalTensor (s : OriginalCore S r R) : ASDAdjoint.CovariantTensor S.bundle r :=
  fun q => (centerFrame S q).symm.toContinuousLinearMap.compContinuousMultilinearMap
    ((s.val (Sum.inr q) (regularCenter S q)).compContinuousLinearMap
      (fun _ => (regularTangentEquiv S q (regularCenter S q)
        (regularCenter_mem S q)).symm.toContinuousLinearMap))

@[simp] theorem physicalTensor_apply (s : OriginalCore S r R)
    (q : ASDGeometry.Complement S.completion) (v : Fin r → TangentSpace (𝓡 4) q) :
    physicalTensor S R s q v = (centerFrame S q).symm
      (s.val (Sum.inr q) (regularCenter S q)
        (fun j => (regularTangentEquiv S q (regularCenter S q)
          (regularCenter_mem S q)).symm (v j))) := rfl

/-- Reconstruction is linear before any Sobolev quotient is taken. -/
def physicalTensorLinear : OriginalCore S r R →ₗ[ℝ] ASDAdjoint.CovariantTensor S.bundle r where
  toFun := physicalTensor S R
  map_add' s t := by
    funext q
    apply ContinuousMultilinearMap.ext
    intro v
    simp only [physicalTensor_apply, NativeCompactCore.add_apply,
      ContinuousMultilinearMap.add_apply, map_add]
    rfl
  map_smul' c s := by
    funext q
    apply ContinuousMultilinearMap.ext
    intro v
    simp only [physicalTensor_apply, NativeCompactCore.smul_apply,
      ContinuousMultilinearMap.smul_apply, map_smul]
    rfl


/-- Literal physical readback in an actual original native chart. -/
def nativeRead (T : ASDAdjoint.CovariantTensor S.bundle r)
    (i : OriginalNativeChart S) (z : OriginalNativeOffAxis S i)
    (v : Fin r → Model 4) : ASDAdjoint.AdjointModel :=
  originalNativeFrame S i z
    (T (originalNativePoint S i z) (fun j => originalNativeTangent S i z (v j)))

theorem frame_tensor_transport (T : ASDAdjoint.CovariantTensor S.bundle r)
    (i : OriginalNativeChart S) (z : OriginalNativeOffAxis S i)
    (q : ASDGeometry.Complement S.completion)
    (h : originalNativePoint S i z = q) (v : Fin r → Model 4) :
    originalNativeFrame S i z (T (originalNativePoint S i z) v) =
      ((originalAdjointFibreCast S h.symm).toContinuousLinearEquiv.trans
        (originalNativeFrame S i z)) (T q v) := by
  subst q
  rfl

theorem physicalTensor_center_read (s : OriginalCore S r R)
    (q : ASDGeometry.Complement S.completion) (v : Fin r → Model 4) :
    nativeRead S (physicalTensor S R s) (Sum.inr q) (regularCenterLift S q) v =
      s.val (Sum.inr q) (regularCenter S q) v := by
  unfold nativeRead
  rw [frame_tensor_transport S (physicalTensor S R s) (Sum.inr q)
    (regularCenterLift S q) q (regularCenter_point S q)]
  change centerFrame S q
    (physicalTensor S R s q (fun j => originalNativeTangent S (Sum.inr q)
      (regularCenterLift S q) (v j))) = _
  simp only [physicalTensor_apply, ContinuousLinearEquiv.apply_symm_apply,
    originalNativeTangent_regular]
  have hv : (fun j => (regularTangentEquiv S q (regularCenter S q)
      (regularCenter_mem S q)).symm
        (originalPreferredChartTangentMap S q (regularCenter S q) (v j))) = v := by
    funext j
    change (regularTangentEquiv S q (regularCenter S q)
      (regularCenter_mem S q)).symm
        (regularTangentEquiv S q (regularCenter S q) (regularCenter_mem S q) (v j)) = v j
    exact ContinuousLinearEquiv.symm_apply_apply _ _
  exact congrArg (s.val (Sum.inr q) (regularCenter S q)) hv


/-- Actual forward tensor transport is obtained from I01 compatibility and
its calibrated ordered transport formula, without atlas orientation laws. -/
theorem core_arrow (s : OriginalCore S r R) (F : OriginalNativeArrow S)
    (x : Model 4) (hx : x ∈ F.change.source) (v : Fin r → Model 4) :
    s.val F.targetChart (F.change x)
      (fun j => originalNativeArrowDerivative S F x (v j)) =
      F.linear x (s.val F.sourceChart x v) := by
  have h := congrArg
    (fun T => T (fun j => originalNativeArrowDerivative S F x (v j)))
    ((NativeCompactCore.core_compatible s).2 F x hx)
  have h2 := R.overlap_apply F x hx (s.val F.sourceChart x)
    (fun j => originalNativeArrowDerivative S F x (v j))
  have h3 := h.trans h2
  simpa only [originalNativeAtlas, originalNativeAdjoint,
    ContinuousLinearEquiv.symm_apply_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ContinuousLinearEquiv.coe_coe] using h3

theorem tensor_value_transport (T : ASDAdjoint.CovariantTensor S.bundle r)
    {p q : ASDGeometry.Complement S.completion} (h : p = q) (v : Fin r → Model 4) :
    h ▸ T p v = T q v := by
  cases h
  rfl

theorem nativeTangent_arrow_value (F : OriginalNativeArrow S)
    (z : OriginalNativeOffAxis S F.sourceChart) (hz : z.val ∈ F.change.source)
    (v : Model 4) :
    originalNativeTangent S F.targetChart (originalNativeArrowPoint S F z hz)
      (originalNativeArrowDerivative S F z.val v) =
      originalNativeTangent S F.sourceChart z v := by
  have h := originalNativeTangent_arrow S F z hz v
  simp only [originalComplementTangent_transport] at h
  have hd := originalNativeArrowDerivative_eq S F z.val hz
  rw [fderivWithin_of_isOpen F.change.open_source hz] at hd
  rw [← hd] at h
  exact h.symm

/-- A physical tensor's actual native readings obey the same forward
coloured-arrow formula as the original compatible family. -/
theorem nativeRead_arrow (T : ASDAdjoint.CovariantTensor S.bundle r)
    (F : OriginalNativeArrow S) (z : OriginalNativeOffAxis S F.sourceChart)
    (hz : z.val ∈ F.change.source) (v : Fin r → Model 4) :
    nativeRead S T F.targetChart (originalNativeArrowPoint S F z hz)
      (fun j => originalNativeArrowDerivative S F z.val (v j)) =
      F.linear z.val (nativeRead S T F.sourceChart z v) := by
  let w := originalNativeArrowPoint S F z hz
  have hb : originalNativePoint S F.targetChart w =
      originalNativePoint S F.sourceChart z :=
    Subtype.ext (F.base_agreement z.val hz)
  have ht : (fun j => originalNativeTangent S F.targetChart w
      (originalNativeArrowDerivative S F z.val (v j))) =
      (fun j => originalNativeTangent S F.sourceChart z (v j)) := by
    funext j
    exact nativeTangent_arrow_value S F z hz (v j)
  unfold nativeRead
  change originalNativeFrame S F.targetChart w
    (T (originalNativePoint S F.targetChart w)
      (fun j => originalNativeTangent S F.targetChart w
        (originalNativeArrowDerivative S F z.val (v j)))) = _
  rw [ht]
  rw [← tensor_value_transport S T hb.symm]
  exact (F.actual_transition z w hz rfl hb
    (T (originalNativePoint S F.sourceChart z)
      (fun j => originalNativeTangent S F.sourceChart z (v j)))).symm


/-- Readback at every original off-axis lift follows from an actual coloured
arrow to the chosen regular lift of that very same physical point. -/
theorem physicalTensor_nativeRead (s : OriginalCore S r R)
    (i : OriginalNativeChart S) (z : OriginalNativeOffAxis S i)
    (v : Fin r → Model 4) :
    nativeRead S (physicalTensor S R s) i z v = s.val i z.val v := by
  let p := originalNativePoint S i z
  let w := regularCenterLift S p
  have hp : originalNativeProjection S i z.val =
      originalNativeProjection S (Sum.inr p) w.val :=
    (congrArg Subtype.val (regularCenter_point S p)).symm
  let D := originalNativeLocalChangeBetween S i (Sum.inr p) z w
  let F := originalNativeLocalChange_toArrow S D
  have hz : z.val ∈ F.change.source :=
    originalNativeLocalChangeBetween_mem S i (Sum.inr p) z w hp
  have hw : F.change z.val = w.val :=
    originalNativeLocalChangeBetween_apply S i (Sum.inr p) z w hp
  have hw' : originalNativeArrowPoint S F z hz = w := Subtype.ext hw
  have hread := nativeRead_arrow S (physicalTensor S R s) F z hz v
  have hcore := core_arrow S R s F z.val hz v
  change nativeRead S (physicalTensor S R s) (Sum.inr p)
    (originalNativeArrowPoint S F z hz)
    (fun j => originalNativeArrowDerivative S F z.val (v j)) =
      F.linear z.val (nativeRead S (physicalTensor S R s) i z v) at hread
  rw [hw', physicalTensor_center_read] at hread
  change s.val (Sum.inr p) (F.change z.val)
    (fun j => originalNativeArrowDerivative S F z.val (v j)) =
      F.linear z.val (s.val i z.val v) at hcore
  rw [hw] at hcore
  exact (F.linear z.val).injective (hread.symm.trans hcore)

/-- The original common ambient support is kept by physical reconstruction. -/
theorem physicalTensor_support (s : OriginalCore S r R)
    (C : Set (Completion.Ambient d))
    (hs : ∀ i x, x ∈ (originalNativeAtlas S).domain i →
      (originalNativeAtlas S).projection i x ∉ C → s.val i x = 0)
    (q : ASDGeometry.Complement S.completion) (hq : q.val ∉ C) :
    physicalTensor S R s q = 0 := by
  have hpoint : (originalNativeAtlas S).projection (Sum.inr q)
      (regularCenter S q) = q.val :=
    congrArg Subtype.val (regularCenter_point S q)
  have hz := hs (Sum.inr q) (regularCenter S q) (regularCenter_mem S q)
    (by simpa only [hpoint] using hq)
  ext v
  simp only [physicalTensor_apply, hz, ContinuousMultilinearMap.zero_apply, map_zero]

theorem physicalTensor_common_compact_support (s : OriginalCore S r R) :
    ∃ C : Set (Completion.Ambient d), IsCompact C ∧
      ∀ q : ASDGeometry.Complement S.completion, q.val ∉ C →
        physicalTensor S R s q = 0 := by
  obtain ⟨C,hC,hs⟩ := NativeCompactCore.core_compactlySupported s
  exact ⟨C,hC,fun q hq => physicalTensor_support S R s C hs q hq⟩

local instance : FiberBundle ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) :=
  S.adjoint.fiberBundle

/-- The literal preferred regular trivialization reads the same family. -/
theorem physicalTensor_regular_coefficient (s : OriginalCore S r R)
    (q : ASDGeometry.Complement S.completion) (x : Model 4)
    (hx : x ∈ originalRegularDomain S q) (index : Fin r → Fin 4) :
    (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) q
      ⟨(extChartAt (𝓡 4) q).symm x,
        physicalTensor S R s ((extChartAt (𝓡 4) q).symm x)
          (fun j => chartFrame q x (index j))⟩).2 =
      s.val (Sum.inr q) x (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (index j)) := by
  let z : OriginalNativeOffAxis S (Sum.inr q) :=
    ⟨x, hx, (originalRegularPoint S q x).property⟩
  have h := physicalTensor_nativeRead S R s (Sum.inr q) z
    (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (index j))
  change (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) q
    ⟨originalRegularPoint S q x, physicalTensor S R s (originalRegularPoint S q x)
      (fun j => originalPreferredChartTangentMap S q x
        (EuclideanSpace.basisFun (Fin 4) ℝ (index j)))⟩).2 = _ at h
  exact h

/-- Native smoothness gives exactly the original physical SmoothTensor
predicate, in its fixed preferred charts and bundle trivializations. -/
theorem physicalTensor_smooth (s : OriginalCore S r R) :
    CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel (physicalTensor S R s) := by
  intro q index
  let v : Fin r → Model 4 := fun j => EuclideanSpace.basisFun (Fin 4) ℝ (index j)
  have hs := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin r => Model 4)
      ASDAdjoint.AdjointModel v).contDiff.comp_contDiffOn
    (NativeCompactCore.core_smooth s (Sum.inr q))
  have hdom : (originalNativeAtlas S).domain (Sum.inr q) =
      (extChartAt (𝓡 4) q).target ∩
        (extChartAt (𝓡 4) q).symm ⁻¹'
          (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) q).baseSet := by
    simp [originalNativeAtlas, originalNativeDomain, originalRegularDomain,
      originalRegularFrameBase, extChartAt]
  rw [hdom] at hs
  apply hs.congr
  intro x hx
  exact (physicalTensor_regular_coefficient S R s q x
    (by simpa [originalNativeAtlas, originalNativeDomain, originalRegularDomain,
      originalRegularFrameBase, extChartAt] using hx) index)

/-- Forward deck transport, including the fixed points, follows from the
actual native core compatibility. -/
theorem core_deck (s : OriginalCore S r R)
    (i : OriginalNativeChart S) (g : ZMod ((originalNativeAtlas S).order i))
    (x : Model 4) (hx : x ∈ (originalNativeAtlas S).domain i) (v : Fin r → Model 4) :
    s.val i ((originalNativeAtlas S).deck i g x)
      (fun j => (originalNativeAtlas S).deckDerivative i g x (v j)) =
      (originalNativeAdjoint S).deck i g (s.val i x v) := by
  have h := congrArg
    (fun T => T (fun j => (originalNativeAtlas S).deckDerivative i g x (v j)))
    ((NativeCompactCore.core_compatible s).1 i g x hx)
  have h2 := R.deck_apply i g x hx (s.val i x)
    (fun j => (originalNativeAtlas S).deckDerivative i g x (v j))
  simpa only [originalNativeAtlas, originalNativeAdjoint, ContinuousLinearEquiv.symm_apply_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ContinuousLinearEquiv.coe_coe] using h.trans h2

theorem physicalTensor_orbifold_smooth (s : OriginalCore S r R) :
    ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas r (physicalTensor S R s) := by
  intro p
  refine ⟨s.val (Sum.inl p), NativeCompactCore.core_smooth s (Sum.inl p), ?_, ?_⟩
  · intro z v
    let w : OriginalNativeOffAxis S (Sum.inl p) := ⟨z.val, z.property⟩
    exact (physicalTensor_nativeRead S R s (Sum.inl p) w v).symm
  · intro k x hx v
    have h := core_deck S R s (Sum.inl p) (k : ZMod nu) x hx v
    have hd : fderiv ℝ (ASDAdjoint.deckCoordinates nu k) x =
        (originalNativeDeckLinear nu (k : ZMod nu)).toContinuousLinearMap := by
      rw [← funext (originalNativeDeckLinear_intCast nu k)]
      exact (originalNativeDeckLinear nu (k : ZMod nu)).toContinuousLinearMap.fderiv
    rw [hd]
    simpa only [originalNativeAtlas, originalNativeDeck, originalNativeDeckLinear_intCast,
      originalNativeAdjoint_deck_intCast, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      ContinuousLinearEquiv.coe_coe] using h

#print axioms physicalTensor
#print axioms physicalTensorLinear
#print axioms physicalTensor_center_read
#print axioms physicalTensor_nativeRead
#print axioms physicalTensor_common_compact_support
#print axioms physicalTensor_smooth
#print axioms physicalTensor_orbifold_smooth
end KnotHolonomy.P036OriginalNativePhysicalCore
