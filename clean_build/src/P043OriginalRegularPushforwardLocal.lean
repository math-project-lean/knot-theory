import P043NativeCoreLocalReading
import P043InitialFibreInstances
import P043RotationTensorPostSmooth
import P043RotationOriginalRegularFrame
import P043RotationOriginalLocalCore

/-! Shared ordinary-chart assembly for the two genuine end inverse
columns. The coordinate map is the actual inverse partial diffeomorphism;
the final coefficient frame is the unchanged original regular frame.
Application modules supply their proved literal physical reading. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 340000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalRegularPushforwardLocal
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open Geometry.GG26CanonicalFibre
open P037OriginalFlat P037NativeAtlas P043RotationNativeCoordinates P026Ordinary
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P036LocalSmoothDescent KnotHolonomy.P036NativeLocalSmoothPullback
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
universe u v w a

private theorem scalar_smooth {X W : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : X→ℝ} {g : X→W} {U : Set X}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) :
    ContDiffOn ℝ ∞ (fun z=>f z • g z) U := hf.smul hg
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ} [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle)
  {M : Type v} [TopologicalSpace M] [T2Space M]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type a} [TopologicalSpace H] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H)
  (D : PartialDiffeomorph I (𝓡 4) M (Complement S.completion) ∞)
  (q : Complement S.completion)

def inverseChart : PartialDiffeomorph (𝓡 4) I (Model 4) M ∞ :=
  (originalRegularLocalChart S q).trans D.symm

theorem change_original (z : Model 4) (hz : z∈(inverseChart x d S I D q).source) :
    z∈originalRegularDomain S q := hz.1.2

theorem change_square (z : Model 4) (hz : z∈(inverseChart x d S I D q).source) :
    D (inverseChart x d S I D q z)=originalRegularPoint S q z := D.right_inv hz.2

theorem change_derivative (z : Model 4) (hz : z∈(inverseChart x d S I D q).source) (v : Model 4) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    mfderiv I (𝓡 4) D (inverseChart x d S I D q z)
      (mfderiv (𝓡 4) I (inverseChart x d S I D q) z v)=originalPreferredChartTangentMap S q z v := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let F := inverseChart x d S I D q
  have he : (D∘F)=ᶠ[𝓝 z] originalRegularLocalChart S q := by
    filter_upwards [F.open_source.mem_nhds hz] with y hy
    exact D.right_inv hy.2
  have hd := he.mfderiv_eq (I:=𝓡 4) (I':=𝓡 4)
  rw [mfderiv_comp z (D.mdifferentiableAt (by simp) (D.map_target hz.2))
    (F.mdifferentiableAt (by simp) hz)] at hd
  exact congrArg (fun L : Model 4→L[ℝ]Model 4=>L v) hd

theorem change_center (z : Model 4) (hz : z∈originalRegularDomain S q)
    (p : M) (hp : p∈D.source) (hpoint : D p=originalRegularPoint S q z) :
    z∈(inverseChart x d S I D q).source := by
  refine ⟨originalRegularLocalChart_mem S q z hz,?_⟩
  have htarget : originalRegularPoint S q z∈D.target := hpoint ▸ D.map_source hp
  exact htarget

local notation "F" => inverseChart x d S I D q
local notation "U" => (F).source
local notation "V0" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup V0 := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V0 := P043InitialFibreInstances.inner x d S hS hAb anchor
variable {ι : Type v} {r : ℕ}
  (C : ι→PartialDiffeomorph I (𝓡 4) M (Model 4) ∞)
  (cv : ∀p : M,∃i,p∈(C i).source)
  (s : OrderedCore x d S hS hAb anchor I C cv r)
  (g : Model 4→ℝ) (hg : ContDiffOn ℝ ∞ g ((inverseChart x d S I D q).source))
  (colour : Model 4→(InitialFibre x d S hS hAb anchor)→L[ℝ]AdjointModel)
  (hcolour : ContDiffOn ℝ ∞ colour ((inverseChart x d S I D q).source))
  (T : CovariantTensor S.bundle r)
  (hread : ∀z∈((inverseChart x d S I D q).source),∀v : Fin r→Model 4,
    (actualOriginalFrame S.bundle (originalRegularPoint S q z)).symm
      (T (originalRegularPoint S q z) (fun j=>originalPreferredChartTangentMap S q z (v j)))=
      g z • colour z (P043NativeCoreLocalReading.field x d S hS hAb anchor I C cv s (inverseChart x d S I D q) z v))

def value (z : Model 4) : NativeOrdered 4 r AdjointModel :=
  (P043RotationOriginalRegularFrame.matrix S q z).compContinuousMultilinearMap
    (g z • (colour z).compContinuousMultilinearMap
      (P043NativeCoreLocalReading.field x d S hS hAb anchor I C cv s F z))

include hg hcolour in
theorem value_smooth : ContDiffOn ℝ ∞
    (value x d S hS hAb anchor I D q C cv s g colour) U := by
  have hin := P043NativeCoreLocalReading.field_smooth x d S hS hAb anchor I C cv s F
  have hco := KnotHolonomy.P043RotationTensorPostSmooth.post_smooth hcolour hin
  have hmat := (P043RotationOriginalRegularFrame.matrix_smooth S q).mono
    (change_original x d S I D q)
  exact KnotHolonomy.P043RotationTensorPostSmooth.post_smooth hmat
    (scalar_smooth (W:=NativeOrdered 4 r AdjointModel) hg hco)

include hread in
theorem value_read (z : Model 4) (hz : z∈U) :
    value x d S hS hAb anchor I D q C cv s g colour z=rawNativeReading S T (.inr q) z := by
  have hdom := change_original x d S I D q z hz
  have hoff : z∈originalNativeOffAxisSet S (.inr q) :=
    ⟨hdom,(originalRegularPoint S q z).property⟩
  rw [rawNativeReading,dif_pos hoff]
  apply ContinuousMultilinearMap.ext
  intro v
  have hr := congrArg (actualOriginalFrame S.bundle (originalRegularPoint S q z)) (hread z hz v)
  rw [LinearIsometryEquiv.apply_symm_apply] at hr
  have hf := P043RotationOriginalRegularFrame.matrix_read S q z hdom
    (g z • colour z (P043NativeCoreLocalReading.field x d S hS hAb anchor I C cv s F z v))
  exact hf.trans (congrArg (originalNativeFrame S (.inr q) ⟨z,hoff⟩) hr.symm)

include hg hcolour hread in
def localData (z : Model 4) (hz : z∈U) :
    LocalSmoothData ((originalNativeAtlas S).domain (.inr q))
      (originalNativeOffAxisSet S (.inr q)) (rawNativeReading S T (.inr q)) z :=
  ⟨U,(F).open_source,hz,change_original x d S I D q,
    value x d S hS hAb anchor I D q C cv s g colour,
    value_smooth x d S hS hAb anchor I D q C cv s g hg colour hcolour,
    fun y hy=>value_read x d S hS hAb anchor I D q C cv s g colour T hread y hy.1⟩

#print axioms change_derivative
#print axioms localData
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalRegularPushforwardLocal
