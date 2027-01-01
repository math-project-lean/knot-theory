import P036LocalSmoothDescent
import P036LocalPhysicalSupport
import P036NativeLocalSmoothPullback
import P053N12OriginalPhysicalFamilyCompatibility

/-! Extension of a compactly supported, deck-equivariant smooth tensor in
one original native chart to an actual globally compatible I01 core.
Full normal-axis gluing uses the original atlas's actual lift completeness;
all-arrow compatibility is proved by physical readback and dense extension. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 250000
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.P036NativeChartGlobalization
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.P002I02
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P036OriginalNativeHodgeInvolution
open KnotHolonomy.P036LocalPhysicalDescent
open KnotHolonomy.P036NativeLocalSmoothPullback
open KnotHolonomy.P036LocalSmoothDescent
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega) {r : ℕ}
local notation "A" => originalNativeAtlas S
local notation "W" => ASDAdjoint.AdjointModel

/-- Off the closed projected support the physical section has the zero
local extension, including at singular points. -/
def zeroLocalData (T : ASDAdjoint.CovariantTensor S.bundle r)
    (C : Set (Completion.Ambient d)) (hC : IsClosed C)
    (hT : ∀ q : ASDGeometry.Complement S.completion, q.val ∉ C → T q = 0)
    (j : OriginalNativeChart S) (x : Model 4) (hx : x ∈ (A).domain j)
    (hcx : (A).projection j x ∉ C) :
    LocalSmoothData ((A).domain j) (originalNativeOffAxisSet S j)
      (rawNativeReading S T j) x := by
  let U := (A).domain j ∩ ((A).projection j ⁻¹' Cᶜ)
  have hU : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    have hc := ((A).projection_continuous j).continuousAt
      ((A).domain_open j |>.mem_nhds hy.1)
    exact inter_mem ((A).domain_open j |>.mem_nhds hy.1)
      (hc.preimage_mem_nhds (hC.isOpen_compl.mem_nhds hy.2))
  refine ⟨U,hU,⟨hx,hcx⟩,Set.inter_subset_left,fun _ => 0,contDiffOn_const,?_⟩
  intro y hy
  rw [rawNativeReading, dif_pos hy.2]
  apply ContinuousMultilinearMap.ext
  intro v
  change 0 = originalNativeFrame S j ⟨y,hy.2⟩
    (T (originalNativePoint S j ⟨y,hy.2⟩)
      (fun k => originalNativeTangent S j ⟨y,hy.2⟩ (v k)))
  rw [hT (originalNativePoint S j ⟨y,hy.2⟩) hy.1.2]
  change 0 = originalNativeFrame S j ⟨y,hy.2⟩ 0
  exact (map_zero _).symm

variable (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
  (originalNativeAdjoint S) r)
variable (i : OriginalNativeChart S) (f : Model 4 → NativeOrdered 4 r W)
  (hSmooth : ContDiffOn ℝ ∞ f (originalNativeDomain S i))
  (hDeck : ∀ (g : ZMod (originalNativeOrder S i)) (x : Model 4),
    x ∈ originalNativeDomain S i → f (originalNativeDeck S i g x) = R.deck i g x (f x))
  (Q : Set (Model 4)) (hQ : IsCompact Q) (hQU : Q ⊆ originalNativeDomain S i)
  (hSupport : tsupport f ⊆ Q)
local notation "T" => chartTensor S R i f
local notation "C" => (A).projection i '' Q

/-- The actual full local representatives, constructed at every chart
point from an actual arrow into the original support chart or from zero. -/
def chartLocalData (j : OriginalNativeChart S) (x : Model 4) (hx : x ∈ (A).domain j) :
    Nonempty (LocalSmoothData ((A).domain j) (originalNativeOffAxisSet S j)
      (rawNativeReading S T j) x) := by
  classical
  letI : T2Space (Completion.Ambient d) := S.completion.ambientT2
  by_cases hc : (A).projection j x ∈ C
  · obtain ⟨y,hy,hyp⟩ := hc
    obtain ⟨a,hsource,htarget,hax,hay⟩ := originalNativeAtlas_lift_complete S
      j i x y hx (hQU hy) hyp.symm
    change a.sourceChart = j at hsource
    change a.targetChart = i at htarget
    change x ∈ a.change.source at hax
    have hsourceSub : a.change.source ⊆ (A).domain j := by
      change a.change.source ⊆ originalNativeDomain S j
      simpa only [hsource] using a.source_subset
    have hsf : ContDiffOn ℝ ∞ f ((A).domain a.targetChart) := by
      change ContDiffOn ℝ ∞ f (originalNativeDomain S a.targetChart)
      simpa only [htarget] using hSmooth
    have htargetRead : ∀ w : OriginalNativeOffAxis S a.targetChart,
        nativeTensorAt S T a.targetChart w = f w.val := by
      intro w
      subst i
      apply ContinuousMultilinearMap.ext
      intro v
      exact chartTensor_read S R a.targetChart f hDeck w v
    refine ⟨⟨a.change.source,a.change.open_source,hax,hsourceSub,
      backwardPull S a f,backwardPull_smooth S a f hsf,?_⟩⟩
    intro y hy
    have hyOff : y ∈ originalNativeOffAxisSet S a.sourceChart := by
      simpa only [hsource] using hy.2
    let z : OriginalNativeOffAxis S a.sourceChart := ⟨y,hyOff⟩
    have hread := backwardPull_read S T a f htargetRead z hy.1
    have hh : nativeTensorAt S T a.sourceChart z = rawNativeReading S T j y := by
      rw [rawNativeReading, dif_pos hy.2]
      cases hsource
      rfl
    exact hread.trans hh
  · exact ⟨zeroLocalData S T C
      (chartTensor_projection_support_compact S i Q hQ hQU).isClosed
      (chartTensor_zero_outside S R i f Q hSupport) j x hx hc⟩

def globalFamily (j : OriginalNativeChart S) : Model 4 → NativeOrdered 4 r W :=
  extension ((A).domain j) (originalNativeOffAxisSet S j) (rawNativeReading S T j)
    (chartLocalData S R i f hSmooth hDeck Q hQ hQU hSupport j)

private theorem regularDense (j : OriginalNativeChart S) (U : Set (Model 4))
    (hU : IsOpen U) (hUD : U ⊆ (A).domain j) :
    U ⊆ closure (U ∩ originalNativeOffAxisSet S j) :=
  originalNativeOpenSource_subset_closure_offAxis S j hU hUD

theorem globalFamily_smooth (j : OriginalNativeChart S) :
    ContDiffOn ℝ ∞ (globalFamily S R i f hSmooth hDeck Q hQ hQU hSupport j) ((A).domain j) :=
  extension_contDiffOn _ _ _ _ (regularDense S j)

theorem globalFamily_read (j : OriginalNativeChart S) (z : OriginalNativeOffAxis S j)
    (v : Fin r → Model 4) :
    globalFamily S R i f hSmooth hDeck Q hQ hQU hSupport j z.val v = nativeRead S T j z v := by
  have h := extension_agrees ((A).domain j) (originalNativeOffAxisSet S j)
    (rawNativeReading S T j) (chartLocalData S R i f hSmooth hDeck Q hQ hQU hSupport j)
    (regularDense S j) (fun _ h => h.1) z.property
  exact congrArg (fun U : NativeOrdered 4 r W => U v) (h.trans (rawNativeReading_read S T j z))

theorem globalFamily_support (j : OriginalNativeChart S) (x : Model 4)
    (hx : x ∈ (A).domain j) (hcx : (A).projection j x ∉ C) :
    globalFamily S R i f hSmooth hDeck Q hQ hQU hSupport j x = 0 := by
  letI : T2Space (Completion.Ambient d) := S.completion.ambientT2
  let p := zeroLocalData S T C
    (chartTensor_projection_support_compact S i Q hQ hQU).isClosed
    (chartTensor_zero_outside S R i f Q hSupport) j x hx hcx
  exact extension_eq_local ((A).domain j) (originalNativeOffAxisSet S j)
    (rawNativeReading S T j) (chartLocalData S R i f hSmooth hDeck Q hQ hQU hSupport j)
    (regularDense S j) hx p p.mem_carrier

/-- Concrete I01 global compact core. Its support witness is the actual
compact projection of the original local compact support. -/
def globalCore : OriginalCore S r R := by
  apply NativeCompactCore.ofFamily («A» := originalNativeAtlas S)
    (F := fun j => NativeOrdered (originalNativeAtlas S).dimension r (OriginalNativeColour S j))
    (R := R.toNativeLinearTransport) (globalFamily S R i f hSmooth hDeck Q hQ hQU hSupport)
    (globalFamily_smooth S R i f hSmooth hDeck Q hQ hQU hSupport)
    (KnotHolonomy.P036NativePhysicalFamilyCompatibility.family_compatible S T
      (globalFamily S R i f hSmooth hDeck Q hQ hQU hSupport)
      (globalFamily_smooth S R i f hSmooth hDeck Q hQ hQU hSupport)
      (globalFamily_read S R i f hSmooth hDeck Q hQ hQU hSupport) R)
    C (chartTensor_projection_support_compact S i Q hQ hQU)
    (globalFamily_support S R i f hSmooth hDeck Q hQ hQU hSupport)
  intro j x hx
  simp only [globalFamily, extension, dif_neg hx]

theorem globalCore_chart (x : Model 4) (hx : x ∈ (A).domain i) :
    (globalCore S R i f hSmooth hDeck Q hQ hQU hSupport).val i x = f x := by
  apply eqOn_of_nativeOffAxis S i _ _
    (globalFamily_smooth S R i f hSmooth hDeck Q hQ hQU hSupport i).continuousOn
    hSmooth.continuousOn _ hx
  intro z
  apply ContinuousMultilinearMap.ext
  intro v
  exact (globalFamily_read S R i f hSmooth hDeck Q hQ hQU hSupport i z v).trans
    (chartTensor_read S R i f hDeck z v)

/-- The same produced section belongs to the original native compact test
stage with the very same local support Q. -/
def globalStage :
    NativeCompactTestStages.nativeChartStage R.toNativeLinearTransport i Q := by
  refine ⟨globalCore S R i f hSmooth hDeck Q hQ hQU hSupport, ?_⟩
  constructor
  · intro x hxQ
    by_cases hx : x ∈ (A).domain i
    · rw [globalCore_chart S R i f hSmooth hDeck Q hQ hQU hSupport x hx]
      by_contra hf
      exact hxQ (hSupport (subset_closure hf))
    · change globalFamily S R i f hSmooth hDeck Q hQ hQU hSupport i x = 0
      simp only [globalFamily, extension, dif_neg hx]
  · exact globalFamily_support S R i f hSmooth hDeck Q hQ hQU hSupport

@[simp] theorem globalStage_val :
    (globalStage S R i f hSmooth hDeck Q hQ hQU hSupport).val =
      globalCore S R i f hSmooth hDeck Q hQ hQU hSupport := rfl

theorem globalCore_physical :
    physicalTensor S R (globalCore S R i f hSmooth hDeck Q hQ hQU hSupport) = T := by
  apply tensor_eq_of_nativeRead_center S
  intro q v
  rw [physicalTensor_nativeRead]
  exact globalFamily_read S R i f hSmooth hDeck Q hQ hQU hSupport _ _ v

#print axioms chartLocalData
#print axioms globalCore
#print axioms globalCore_chart
#print axioms globalCore_physical
#print axioms globalStage
end KnotHolonomy.P036NativeChartGlobalization
