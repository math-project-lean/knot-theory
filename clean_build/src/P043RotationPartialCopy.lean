import P053N12NativeCoverCore
import P043RotationNativePullback

/-! Actual all-slot tensor pullback through a genuine open native posting.
The coordinate formula and compatibility use its true differential. A
cutoff supported inside the posting domain makes the zero extension smooth. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationPartialCopy
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open P037OriginalFlat P037NativeAtlas P043RotationNativeCoordinates NativeInvariantSmoothing

universe u v w r w' r'
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  {M N : Type v} [TopologicalSpace M] [T2Space M] [TopologicalSpace N] [T2Space N]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type r} [TopologicalSpace H] [ChartedSpace H M]
  {E' : Type w'} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type r'} [TopologicalSpace H'] [ChartedSpace H' N]
  (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
  {m : ℕ} {ι κ : Type v}
  (C : ι→ PartialDiffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)
  (covers : ∀p : M,∃i,p∈(C i).source)
  (D : κ→ PartialDiffeomorph J 𝓘(ℝ,NativeE m) N (NativeE m) ∞)
  (newcovers : ∀p : N,∃i,p∈(D i).source)
  (F : PartialDiffeomorph J I N M ∞)
  {q : ℕ} (s : OrderedCore x d S hS hAb anchor I C covers q)
  (f : N→ ℝ)

local notation "V" => InitialFibre x d S hS hAb anchor

def pointTensor (p : N) : ContinuousMultilinearMap ℝ (fun _ : Fin q=> E') V :=
  (tangent x d S hS hAb anchor I C covers s (F p)).compContinuousLinearMap
    (fun _=> mfderiv J I F p)

def localField (j : κ) (z : NativeE m) : NativeOrdered m q V :=
  f ((D j).symm z) •
    (pointTensor x d S hS hAb anchor I J C covers F s ((D j).symm z)).compContinuousLinearMap
      (fun _=> mfderiv 𝓘(ℝ,NativeE m) J (D j).symm z)

def family (j : κ) (z : NativeE m) : NativeOrdered m q V := by
  classical
  exact if z∈(D j).target then localField x d S hS hAb anchor I J C covers D F s f j z else 0

theorem family_read (j : κ) (z : NativeE m) (hz : z∈(D j).target) :
    family x d S hS hAb anchor I J C covers D F s f j z=
      localField x d S hS hAb anchor I J C covers D F s f j z := if_pos hz

def chartMap (i : ι) (j : κ) :
    PartialDiffeomorph 𝓘(ℝ,NativeE m) 𝓘(ℝ,NativeE m) (NativeE m) (NativeE m) ∞ :=
  (D j).symm.trans (F.trans (C i))

theorem chart_derivative (i : ι) (j : κ) (z : NativeE m)
    (hz : z∈(chartMap I J C D F i j).source) :
    fderiv ℝ (chartMap I J C D F i j) z=
      (mfderiv I 𝓘(ℝ,NativeE m) (C i) (F ((D j).symm z))).comp
        ((mfderiv J I F ((D j).symm z)).comp
          (mfderiv 𝓘(ℝ,NativeE m) J (D j).symm z)) := by
  have h1 := mfderiv_comp z ((F.trans (C i)).mdifferentiableAt (by simp) hz.2)
    ((D j).symm.mdifferentiableAt (by simp) hz.1)
  have h2 := mfderiv_comp ((D j).symm z)
    ((C i).mdifferentiableAt (by simp) hz.2.2) (F.mdifferentiableAt (by simp) hz.2.1)
  change mfderiv 𝓘(ℝ,NativeE m) 𝓘(ℝ,NativeE m) (chartMap I J C D F i j) z=_ at h1
  rw [mfderiv_eq_fderiv] at h1
  change fderiv ℝ (chartMap I J C D F i j) z=
    (mfderiv J 𝓘(ℝ,NativeE m) (F.trans (C i)) ((D j).symm z)).comp
      (mfderiv 𝓘(ℝ,NativeE m) J (D j).symm z) at h1
  change (mfderiv J 𝓘(ℝ,NativeE m) (F.trans (C i)) ((D j).symm z) :
      E'→L[ℝ]NativeE m)=
    (mfderiv I 𝓘(ℝ,NativeE m) (C i) (F ((D j).symm z))).comp
      (mfderiv J I F ((D j).symm z)) at h2
  rw [h2] at h1
  exact h1

theorem localField_chart (i : ι) (j : κ) (z : NativeE m)
    (hz : z∈(chartMap I J C D F i j).source) (v : Fin q→ NativeE m) :
    localField x d S hS hAb anchor I J C covers D F s f j z v=
      f ((D j).symm z) •
        s.val i (chartMap I J C D F i j z)
          (fun a=> fderiv ℝ (chartMap I J C D F i j) z (v a)) := by
  rw [chart_derivative I J C D F i j z hz]
  exact congrArg (fun a : V=> f ((D j).symm z) • a)
    (tangent_at_chart x d S hS hAb anchor I C covers s i (F ((D j).symm z)) hz.2.2
      (fun a=> mfderiv J I F ((D j).symm z)
        (mfderiv 𝓘(ℝ,NativeE m) J (D j).symm z (v a))))

theorem inverse_overlap (i j : κ) (z : NativeE m) (hz : z∈(overlap J D i j).source) :
    (D j).symm (overlap J D i j z)=(D i).symm z :=
  (D j).left_inv hz.2

theorem inverse_overlap_derivative (i j : κ) (z : NativeE m)
    (hz : z∈(overlap J D i j).source) :
    (mfderiv 𝓘(ℝ,NativeE m) J (D j).symm (overlap J D i j z)).comp
      (fderiv ℝ (overlap J D i j) z)=mfderiv 𝓘(ℝ,NativeE m) J (D i).symm z := by
  have he : ((D j).symm ∘ overlap J D i j) =ᶠ[𝓝 z] (D i).symm := by
    filter_upwards [(overlap J D i j).open_source.mem_nhds hz] with y hy
    exact inverse_overlap J D i j y hy
  have hd : mfderiv 𝓘(ℝ,NativeE m) J ((D j).symm ∘ overlap J D i j) z=
      mfderiv 𝓘(ℝ,NativeE m) J (D i).symm z := he.mfderiv_eq
  rw [mfderiv_comp z ((D j).symm.mdifferentiableAt (by simp) ((D j).map_source hz.2))
      ((overlap J D i j).mdifferentiableAt (by simp) hz),mfderiv_eq_fderiv] at hd
  exact hd

theorem localField_covariant (i j : κ) (z : NativeE m)
    (hz : z∈(overlap J D i j).source) (v : Fin q→ NativeE m) :
    localField x d S hS hAb anchor I J C covers D F s f j (overlap J D i j z)
      (fun a=> fderiv ℝ (overlap J D i j) z (v a))=
      localField x d S hS hAb anchor I J C covers D F s f i z v := by
  change f ((D j).symm (overlap J D i j z)) •
    pointTensor x d S hS hAb anchor I J C covers F s ((D j).symm (overlap J D i j z))
      (fun a=> mfderiv 𝓘(ℝ,NativeE m) J (D j).symm (overlap J D i j z)
        (fderiv ℝ (overlap J D i j) z (v a))) =
    f ((D i).symm z) • pointTensor x d S hS hAb anchor I J C covers F s ((D i).symm z)
      (fun a=> mfderiv 𝓘(ℝ,NativeE m) J (D i).symm z (v a))
  rw [inverse_overlap J D i j z hz]
  congr 2
  funext a
  exact congrArg (fun L=> L (v a)) (inverse_overlap_derivative J D i j z hz)

theorem family_covariant (i j : κ) (z : NativeE m)
    (hz : z∈(overlap J D i j).source) (v : Fin q→ NativeE m) :
    family x d S hS hAb anchor I J C covers D F s f j (overlap J D i j z)
      (fun a=> fderiv ℝ (overlap J D i j) z (v a))=
      family x d S hS hAb anchor I J C covers D F s f i z v := by
  erw [family_read x d S hS hAb anchor I J C covers D F s f j _ ((D j).map_source hz.2),
    family_read x d S hS hAb anchor I J C covers D F s f i z hz.1]
  exact localField_covariant x d S hS hAb anchor I J C covers D F s f i j z hz v

variable (hf : ContMDiff J 𝓘(ℝ) ∞ f) (hsupport : tsupport f⊆F.source)

include hf hsupport in
theorem family_smooth (j : κ) :
    ContDiffOn ℝ ∞ (family x d S hS hAb anchor I J C covers D F s f j) (D j).target := by
  intro z hz
  by_cases hp : (D j).symm z∈F.source
  · obtain ⟨i,hi⟩ := covers (F ((D j).symm z))
    let R := chartMap I J C D F i j
    have hr : z∈R.source := ⟨hz,hp,hi⟩
    have hR : ContDiffOn ℝ ∞ R R.source := R.contMDiffOn_toFun.contDiffOn
    have hD : ContDiffOn ℝ ∞ (fderiv ℝ R) R.source := by
      intro y hy
      exact ((hR.contDiffAt (R.open_source.mem_nhds hy)).fderiv_right (by simp)).contDiffWithinAt
    have hfield : ContDiffOn ℝ ∞ (s.val i ∘ R) R.source :=
      (NativeCompactCore.core_smooth s i).comp hR (fun y hy=> (C i).map_source hy.2.2)
    have hh := orderedPullback_smooth m q V R.source (s.val i ∘ R) (fderiv ℝ R) hfield hD
    have hscalar : ContDiffOn ℝ ∞ (f ∘ (D j).symm) R.source :=
      (hf.comp_contMDiffOn (D j).symm.contMDiffOn_toFun).contDiffOn.mono (fun _ h=> h.1)
    have he : family x d S hS hAb anchor I J C covers D F s f j =ᶠ[𝓝 z]
        (fun y=> f ((D j).symm y) •
          (s.val i (R y)).compContinuousLinearMap (fun _=> fderiv ℝ R y)) := by
      filter_upwards [R.open_source.mem_nhds hr] with y hy
      rw [family_read x d S hS hAb anchor I J C covers D F s f j y hy.1]
      apply ContinuousMultilinearMap.ext
      intro v
      exact localField_chart x d S hS hAb anchor I J C covers D F s f i j y hy v
    exact ((hscalar.smul hh).contDiffAt (R.open_source.mem_nhds hr)).congr_of_eventuallyEq
      he |>.contDiffWithinAt
  · have hnot : (D j).symm z∉tsupport f := fun h=> hp (hsupport h)
    have hzero := (notMem_tsupport_iff_eventuallyEq.mp hnot).comp_tendsto
      ((D j).symm.toOpenPartialHomeomorph.continuousOn.continuousAt
        ((D j).open_target.mem_nhds hz))
    have he : family x d S hS hAb anchor I J C covers D F s f j =ᶠ[𝓝 z] (fun _=> 0) := by
      filter_upwards [(D j).open_target.mem_nhds hz,hzero] with y hy he
      rw [family_read x d S hS hAb anchor I J C covers D F s f j y hy]
      change f ((D j).symm y)=0 at he
      simp only [localField,he]
      apply ContinuousMultilinearMap.ext
      intro v
      change (0 : ℝ) • _ = (0 : V)
      exact zero_smul ℝ _
    exact (contDiffAt_const.congr_of_eventuallyEq he).contDiffWithinAt

def core (K : Set N) (hK : IsCompact K)
    (hzero : ∀j z,z∈(D j).target→ (D j).symm z∉K→
      localField x d S hS hAb anchor I J C covers D F s f j z=0) :
    OrderedCore x d S hS hAb anchor J D newcovers q :=
  ofCovariant x d S hS hAb anchor J D newcovers
    (family x d S hS hAb anchor I J C covers D F s f)
    (family_smooth x d S hS hAb anchor I J C covers D F s f hf hsupport)
    (family_covariant x d S hS hAb anchor I J C covers D F s f) K hK
    (fun j z hz hp=> (family_read x d S hS hAb anchor I J C covers D F s f j z hz).trans (hzero j z hz hp))
    (fun _ _ hz=> if_neg hz)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationPartialCopy
