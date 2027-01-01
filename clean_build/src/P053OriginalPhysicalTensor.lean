import P053OriginalProductTangentMetric
import P053E29RetainedI13

/-! The actual tensor represented by an original native compact core,
expressed in the one original global adjoint frame and the physical
tangent space. Every native chart gives the same value off the divisor.
The proof uses the actual original coloured arrow and every tangent slot. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 320000
set_option maxRecDepth 4096
open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff
namespace P053.OriginalPhysicalTensor
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDAdjoint
open KnotHolonomy.ContractRevision20261117.SourceForward0306 NativeFiniteJets
open KnotHolonomy.P002I02 P026Ordinary
universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)

abbrev Core (q : ℕ) := NativeCompactCore.Core (originalNativeAtlas S)
  (fun _ => NativeOrdered 4 q AdjointModel)
  (E29RetainedI13.ordered S q).toNativeLinearTransport

def colour (i : OriginalNativeChart S) (z : OriginalNativeOffAxis S i) :
    AdjointModel ≃ₗᵢ[ℝ] AdjointModel :=
  (originalNativeFrameIsometry S i z).symm.trans
    (actualOriginalFrame S.bundle (originalNativePoint S i z)).symm

private theorem global_cast {p q : Complement S.completion} (h : p = q)
    (v : Fiber S.bundle p) :
    (actualOriginalFrame S.bundle q).symm (h ▸ v) =
      (actualOriginalFrame S.bundle p).symm v := by
  subst q
  rfl

theorem colour_arrow (F : OriginalNativeArrow S) (z : OriginalNativeOffAxis S F.sourceChart)
    (hz : z.val ∈ F.change.source) (b : AdjointModel) :
    colour S F.targetChart (originalNativeArrowPoint S F z hz) (F.linear z.val b) =
      colour S F.sourceChart z b := by
  let w := originalNativeArrowPoint S F z hz
  let hb := originalNativeArrowPoint_base S F z hz
  have h := F.actual_transition z w hz rfl hb ((originalNativeFrame S F.sourceChart z).symm b)
  rw [ContinuousLinearEquiv.apply_symm_apply] at h
  change (actualOriginalFrame S.bundle (originalNativePoint S F.targetChart w)).symm
      ((originalNativeFrame S F.targetChart w).symm (F.linear z.val b)) = _
  rw [h,ContinuousLinearEquiv.symm_apply_apply]
  exact global_cast S hb.symm _

def inChart {q : ℕ} (a : Core S q) (i : OriginalNativeChart S)
    (z : OriginalNativeOffAxis S i) : NativeOrdered 4 q AdjointModel :=
  (colour S i z).toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
    ((a.val i z.val).compContinuousLinearMap
      (fun _ => (originalNativeTangentEquiv S hS i z).symm.toContinuousLinearMap))

theorem core_arrow {q : ℕ} (a : Core S q) (F : OriginalNativeArrow S)
    (z : NativeE 4) (hz : z ∈ F.change.source) (v : Fin q → NativeE 4) :
    a.val F.targetChart (F.change z) (fun j => fderiv ℝ F.change z (v j)) =
      F.linear z (a.val F.sourceChart z v) := by
  have h := congrArg
    (fun T : NativeOrdered 4 q AdjointModel => T (fun j => fderiv ℝ F.change z (v j)))
    (a.property.2.1.2 F z hz)
  exact h.trans (GG29Construction.ordered_true_slots (originalNativeAtlas S)
    (OriginalNativeColour S) (originalNativeAdjoint S) q F z hz _ v)

theorem tangent_inverse_arrow (F : OriginalNativeArrow S)
    (z : OriginalNativeOffAxis S F.sourceChart) (hz : z.val ∈ F.change.source)
    (v : NativeE 4) :
    (originalNativeTangentEquiv S hS F.targetChart (originalNativeArrowPoint S F z hz)).symm v =
      fderiv ℝ F.change z.val ((originalNativeTangentEquiv S hS F.sourceChart z).symm v) := by
  apply (originalNativeTangentEquiv S hS F.targetChart (originalNativeArrowPoint S F z hz)).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  change v = originalNativeTangent S F.targetChart (originalNativeArrowPoint S F z hz)
    (fderiv ℝ F.change z.val ((originalNativeTangentEquiv S hS F.sourceChart z).symm v))
  have ht := originalNativeTangent_arrow S F z hz
    ((originalNativeTangentEquiv S hS F.sourceChart z).symm v)
  have ht' : originalNativeTangent S F.sourceChart z
      ((originalNativeTangentEquiv S hS F.sourceChart z).symm v) =
      originalNativeTangent S F.targetChart (originalNativeArrowPoint S F z hz)
        (fderiv ℝ F.change z.val ((originalNativeTangentEquiv S hS F.sourceChart z).symm v)) := by
    simpa only [originalComplementTangent_transport] using ht
  exact ((originalNativeTangentEquiv S hS F.sourceChart z).apply_symm_apply v).symm.trans ht'

theorem inChart_arrow {q : ℕ} (a : Core S q) (F : OriginalNativeArrow S)
    (z : OriginalNativeOffAxis S F.sourceChart) (hz : z.val ∈ F.change.source) :
    inChart S hS a F.targetChart (originalNativeArrowPoint S F z hz) =
      inChart S hS a F.sourceChart z := by
  apply ContinuousMultilinearMap.ext
  intro v
  change colour S F.targetChart (originalNativeArrowPoint S F z hz)
    (a.val F.targetChart (F.change z.val)
      (fun j => (originalNativeTangentEquiv S hS F.targetChart
        (originalNativeArrowPoint S F z hz)).symm (v j))) = _
  simp_rw [tangent_inverse_arrow S hS F z hz]
  rw [core_arrow S a F z.val hz,colour_arrow]
  rfl

theorem inChart_samePoint {q : ℕ} (a : Core S q) (i j : OriginalNativeChart S)
    (z : OriginalNativeOffAxis S i) (w : OriginalNativeOffAxis S j)
    (h : originalNativeProjection S i z.val = originalNativeProjection S j w.val) :
    inChart S hS a i z = inChart S hS a j w := by
  let F := originalNativeLocalChange_toArrow S (originalNativeLocalChangeBetween S i j z w)
  have hz : z.val ∈ F.change.source := originalNativeLocalChangeBetween_mem S i j z w h
  have hw : originalNativeArrowPoint S F z hz = w :=
    Subtype.ext (originalNativeLocalChangeBetween_apply S i j z w h)
  have he := inChart_arrow S hS a F z hz
  rw [hw] at he
  exact he.symm

def selfLift (p : Complement S.completion) : OriginalNativeOffAxis S (.inr p) :=
  ⟨(chartAt (NativeE 4) p) p,originalRegularDomain_self S p,by
    change originalRegularProjection S p ((chartAt (NativeE 4) p) p) ∉ _
    rw [originalRegularProjection_self]
    exact p.property⟩

def value {q : ℕ} (a : Core S q) (p : Complement S.completion) :
    NativeOrdered 4 q AdjointModel := inChart S hS a (.inr p) (selfLift S p)

theorem value_readback {q : ℕ} (a : Core S q) (i : OriginalNativeChart S)
    (z : OriginalNativeOffAxis S i) :
    value S hS a (originalNativePoint S i z) = inChart S hS a i z := by
  apply inChart_samePoint
  exact originalRegularProjection_self S (originalNativePoint S i z)

/-- Reading the actual original compact core at a physical point is
linear, with the same colour frame and every original tangent slot. -/
def valueLinear (q : ℕ) (p : Complement S.completion) :
    Core S q →ₗ[ℝ] NativeOrdered 4 q AdjointModel where
  toFun a := value S hS a p
  map_add' a b := by
    apply ContinuousMultilinearMap.ext
    intro v
    let i : OriginalNativeChart S := .inr p
    let zi := selfLift S p
    let w : Fin q → NativeE 4 := fun j => (originalNativeTangentEquiv S hS i zi).symm (v j)
    change colour S i zi (a.val i zi.val w + b.val i zi.val w) =
      colour S i zi (a.val i zi.val w) + colour S i zi (b.val i zi.val w)
    exact map_add (colour S i zi) _ _
  map_smul' r a := by
    apply ContinuousMultilinearMap.ext
    intro v
    let i : OriginalNativeChart S := .inr p
    let zi := selfLift S p
    let w : Fin q → NativeE 4 := fun j => (originalNativeTangentEquiv S hS i zi).symm (v j)
    change colour S i zi (r • a.val i zi.val w) = r • colour S i zi (a.val i zi.val w)
    exact map_smul (colour S i zi) r _

#print axioms colour_arrow
#print axioms core_arrow
#print axioms tangent_inverse_arrow
#print axioms inChart_samePoint
#print axioms value_readback
#print axioms valueLinear
end P053.OriginalPhysicalTensor
