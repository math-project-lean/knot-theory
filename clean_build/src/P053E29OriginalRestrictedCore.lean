import P053N12NativeCoverCore
import P053E29OriginalQuotientAtlasAllRefinement

/-! Exact inverse passage between an original full native cover and its
all-original-chart/centre finite-window refinement. Values are unchanged
on each smaller chart, and support is the same compact subset of the
unchanged covering manifold. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function Filter Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationRestrictedCore
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open P037OriginalFlat P037NativeAtlas P043RotationNativeCoordinates
open P043QuotientAtlasAllRefinement

universe u v w r
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  {M : Type v} [TopologicalSpace M] [T2Space M]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type r} [TopologicalSpace H] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) {m : ℕ} {ι : Type v}
  (C : ι→ PartialDiffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)
  (covers : ∀p : M,∃i,p∈(C i).source)
  (base : ZMod n→ Diffeomorph I I M M ∞)
  (base_zero : ∀p,base 0 p=p)
  (base_add : ∀k l p,base (k+l) p=base k (base l p))
  (dichotomy : ∀p : M,(∀k,base k p=p) ∨ Injective (fun k=>base k p))

local notation "Cs" => charts I C base base_zero base_add dichotomy
local notation "cv" => charts_cover I C base covers base_zero base_add dichotomy
local notation "V" => InitialFibre x d S hS hAb anchor
local notation "Old" q => OrderedCore x d S hS hAb anchor I C covers q
local notation "Small" q => OrderedCore x d S hS hAb anchor I Cs cv q

def pointIndex (i : ι) (z : NativeE m) (hz : z∈(C i).target) : Index I C :=
  ⟨i,⟨(C i).symm z,(C i).map_target hz⟩⟩

theorem pointIndex_target (i : ι) (z : NativeE m) (hz : z∈(C i).target) :
    z∈(Cs (pointIndex I C i z hz)).target := by
  have hp := (Cs (pointIndex I C i z hz)).map_source
    (charts_center I C base base_zero base_add dichotomy (pointIndex I C i z hz))
  change C i ((C i).symm z)∈(Cs (pointIndex I C i z hz)).target at hp
  erw [(C i).right_inv hz] at hp
  exact hp

theorem overlap_source (p q : Index I C) (z : NativeE m)
    (hz : z∈(overlap I Cs p q).source) :
    z∈(overlap I C p.1 q.1).source :=
  ⟨charts_target_subset I C base base_zero base_add dichotomy p hz.1,
    charts_source_subset I C base base_zero base_add dichotomy q hz.2⟩

theorem overlap_function (p q : Index I C) :
    (overlap I Cs p q : NativeE m→ NativeE m)=overlap I C p.1 q.1 := rfl

variable {q : ℕ}

def restrictFamily (s : Old q) (p : Index I C) (z : NativeE m) : NativeOrdered m q V := by
  classical
  exact if z∈(Cs p).target then s.val p.1 z else 0

theorem restrictFamily_read (s : Old q) (p : Index I C) (z : NativeE m)
    (hz : z∈(Cs p).target) :
    restrictFamily x d S hS hAb anchor I C covers base base_zero base_add dichotomy s p z=
      s.val p.1 z := if_pos hz

def restrict (s : Old q) : Small q := by
  let K := (NativeCompactCore.core_compactlySupported s).choose
  have hK := (NativeCompactCore.core_compactlySupported s).choose_spec.1
  have hzero := (NativeCompactCore.core_compactlySupported s).choose_spec.2
  refine ofCovariant x d S hS hAb anchor I Cs cv
    (restrictFamily x d S hS hAb anchor I C covers base base_zero base_add dichotomy s)
    ?_ ?_ K hK ?_ ?_
  · intro p
    apply ((NativeCompactCore.core_smooth s p.1).mono
      (charts_target_subset I C base base_zero base_add dichotomy p)).congr
    intro z hz
    exact restrictFamily_read x d S hS hAb anchor I C covers base base_zero base_add dichotomy s p z hz
  · intro p r z hz v
    erw [restrictFamily_read x d S hS hAb anchor I C covers base base_zero base_add dichotomy s r _
        ((Cs r).map_source hz.2),
      restrictFamily_read x d S hS hAb anchor I C covers base base_zero base_add dichotomy s p z hz.1]
    exact covariance x d S hS hAb anchor I C covers s p.1 r.1 z
      (overlap_source I C base base_zero base_add dichotomy p r z hz) v
  · intro p z hz hp
    rw [restrictFamily_read x d S hS hAb anchor I C covers base base_zero base_add dichotomy s p z hz]
    exact hzero p.1 z (charts_target_subset I C base base_zero base_add dichotomy p hz) hp
  · intro p z hz
    exact if_neg hz

theorem restrict_read (s : Old q) (p : Index I C) (z : NativeE m)
    (hz : z∈(Cs p).target) :
    (restrict x d S hS hAb anchor I C covers base base_zero base_add dichotomy s).val p z=
      s.val p.1 z :=
  restrictFamily_read x d S hS hAb anchor I C covers base base_zero base_add dichotomy s p z hz

theorem same_old_chart (s : Small q) (p r : Index I C) (he : p.1=r.1)
    (z : NativeE m) (hp : z∈(Cs p).target) (hr : z∈(Cs r).target) :
    s.val p z=s.val r z := by
  have hz : z∈(C p.1).target := charts_target_subset I C base base_zero base_add dichotomy p hp
  have hpr : z∈(overlap I Cs p r).source := by
    refine ⟨hp,?_⟩
    have hh := (Cs r).map_target hr
    change (C r.1).symm z∈(Cs r).source at hh
    change (C p.1).symm z∈(Cs r).source
    rw [he]
    exact hh
  have hv : overlap I Cs p r z=z := by
    change C r.1 ((C p.1).symm z)=z
    rw [←he]
    exact (C p.1).right_inv hz
  have hg : (overlap I Cs p r : NativeE m→ NativeE m)=ᶠ[𝓝 z] id := by
    filter_upwards [(C p.1).open_target.mem_nhds hz] with y hy
    change C r.1 ((C p.1).symm y)=y
    rw [←he]
    exact (C p.1).right_inv hy
  have hd : fderiv ℝ (overlap I Cs p r) z=ContinuousLinearMap.id ℝ (NativeE m) := by
    rw [hg.fderiv_eq]
    exact fderiv_id
  apply ContinuousMultilinearMap.ext
  intro v
  have hh := covariance x d S hS hAb anchor I Cs cv s p r z hpr v
  rw [hv,hd] at hh
  exact hh.symm

def liftFamily (s : Small q) (i : ι) (z : NativeE m) : NativeOrdered m q V := by
  classical
  exact if hz : z∈(C i).target then s.val (pointIndex I C i z hz) z else 0

theorem liftFamily_read (s : Small q) (p : Index I C) (z : NativeE m)
    (hz : z∈(Cs p).target) :
    liftFamily x d S hS hAb anchor I C covers base base_zero base_add dichotomy s p.1 z=s.val p z := by
  have ht := charts_target_subset I C base base_zero base_add dichotomy p hz
  rw [liftFamily,dif_pos ht]
  exact same_old_chart x d S hS hAb anchor I C covers base base_zero base_add dichotomy s
    (pointIndex I C p.1 z ht) p rfl z
    (pointIndex_target I C base base_zero base_add dichotomy p.1 z ht) hz

theorem liftFamily_smooth (s : Small q) (i : ι) :
    ContDiffOn ℝ ∞
      (liftFamily x d S hS hAb anchor I C covers base base_zero base_add dichotomy s i)
      (C i).target := by
  intro z hz
  let p := pointIndex I C i z hz
  have hp : z∈(Cs p).target := pointIndex_target I C base base_zero base_add dichotomy i z hz
  have he : liftFamily x d S hS hAb anchor I C covers base base_zero base_add dichotomy s i
      =ᶠ[𝓝 z] s.val p := by
    filter_upwards [(Cs p).open_target.mem_nhds hp] with y hy
    exact liftFamily_read x d S hS hAb anchor I C covers base base_zero base_add dichotomy s p y hy
  exact ((NativeCompactCore.core_smooth s p).contDiffAt ((Cs p).open_target.mem_nhds hp)).congr_of_eventuallyEq
    he |>.contDiffWithinAt

theorem liftFamily_covariant (s : Small q) (i j : ι) (z : NativeE m)
    (hz : z∈(overlap I C i j).source) (v : Fin q→ NativeE m) :
    liftFamily x d S hS hAb anchor I C covers base base_zero base_add dichotomy s j
      (overlap I C i j z) (fun a=>fderiv ℝ (overlap I C i j) z (v a))=
    liftFamily x d S hS hAb anchor I C covers base base_zero base_add dichotomy s i z v := by
  let p := pointIndex I C i z hz.1
  let r := pointIndex I C j (overlap I C i j z) ((C j).map_source hz.2)
  have hp : z∈(Cs p).target := pointIndex_target I C base base_zero base_add dichotomy i z hz.1
  have hr : overlap I C i j z∈(Cs r).target :=
    pointIndex_target I C base base_zero base_add dichotomy j _ ((C j).map_source hz.2)
  have hpr : z∈(overlap I Cs p r).source := by
    refine ⟨hp,?_⟩
    have hh := (Cs r).map_target hr
    change (C j).symm (C j ((C i).symm z))∈(Cs r).source at hh
    erw [(C j).left_inv hz.2] at hh
    exact hh
  have hh := covariance x d S hS hAb anchor I Cs cv s p r z hpr v
  erw [←liftFamily_read x d S hS hAb anchor I C covers base base_zero base_add dichotomy s r _ hr,
    ←liftFamily_read x d S hS hAb anchor I C covers base base_zero base_add dichotomy s p z hp] at hh
  exact hh

def lift (s : Small q) : Old q := by
  let K := (NativeCompactCore.core_compactlySupported s).choose
  have hK := (NativeCompactCore.core_compactlySupported s).choose_spec.1
  have hzero := (NativeCompactCore.core_compactlySupported s).choose_spec.2
  refine ofCovariant x d S hS hAb anchor I C covers
    (liftFamily x d S hS hAb anchor I C covers base base_zero base_add dichotomy s)
    (liftFamily_smooth x d S hS hAb anchor I C covers base base_zero base_add dichotomy s)
    (liftFamily_covariant x d S hS hAb anchor I C covers base base_zero base_add dichotomy s)
    K hK ?_ ?_
  · intro i z hz hp
    let p := pointIndex I C i z hz
    have hh := pointIndex_target I C base base_zero base_add dichotomy i z hz
    erw [liftFamily_read x d S hS hAb anchor I C covers base base_zero base_add dichotomy s p z hh]
    exact hzero p z hh hp
  · intro i z hz
    exact dif_neg hz

theorem lift_read (s : Small q) (p : Index I C) (z : NativeE m) (hz : z∈(Cs p).target) :
    (lift x d S hS hAb anchor I C covers base base_zero base_add dichotomy s).val p.1 z=s.val p z :=
  liftFamily_read x d S hS hAb anchor I C covers base base_zero base_add dichotomy s p z hz

theorem lift_restrict (s : Old q) :
    lift x d S hS hAb anchor I C covers base base_zero base_add dichotomy
      (restrict x d S hS hAb anchor I C covers base base_zero base_add dichotomy s)=s := by
  apply NativeCompactCore.ext_on
  intro i z hz
  let p := pointIndex I C i z hz
  have hp := pointIndex_target I C base base_zero base_add dichotomy i z hz
  erw [lift_read x d S hS hAb anchor I C covers base base_zero base_add dichotomy _ p z hp,
    restrict_read x d S hS hAb anchor I C covers base base_zero base_add dichotomy s p z hp]
  rfl

theorem restrict_lift (s : Small q) :
    restrict x d S hS hAb anchor I C covers base base_zero base_add dichotomy
      (lift x d S hS hAb anchor I C covers base base_zero base_add dichotomy s)=s := by
  apply NativeCompactCore.ext_on
  intro p z hz
  rw [restrict_read,lift_read x d S hS hAb anchor I C covers base base_zero base_add dichotomy s p z hz]
  exact hz

def equivalence : (Old q) ≃ₗ[ℝ] (Small q) where
  toFun := restrict x d S hS hAb anchor I C covers base base_zero base_add dichotomy
  invFun := lift x d S hS hAb anchor I C covers base base_zero base_add dichotomy
  left_inv := lift_restrict x d S hS hAb anchor I C covers base base_zero base_add dichotomy
  right_inv := restrict_lift x d S hS hAb anchor I C covers base base_zero base_add dichotomy
  map_add' s t := by
    apply NativeCompactCore.ext_on
    intro p z hz
    change (restrict x d S hS hAb anchor I C covers base base_zero base_add dichotomy (s+t)).val p z=
      (restrict x d S hS hAb anchor I C covers base base_zero base_add dichotomy s).val p z+
      (restrict x d S hS hAb anchor I C covers base base_zero base_add dichotomy t).val p z
    rw [restrict_read x d S hS hAb anchor I C covers base base_zero base_add dichotomy (s+t) p z hz,
      restrict_read x d S hS hAb anchor I C covers base base_zero base_add dichotomy s p z hz,
      restrict_read x d S hS hAb anchor I C covers base base_zero base_add dichotomy t p z hz]
    rfl
  map_smul' c s := by
    apply NativeCompactCore.ext_on
    intro p z hz
    change (restrict x d S hS hAb anchor I C covers base base_zero base_add dichotomy (c • s)).val p z=
      c • (restrict x d S hS hAb anchor I C covers base base_zero base_add dichotomy s).val p z
    rw [restrict_read x d S hS hAb anchor I C covers base base_zero base_add dichotomy (c • s) p z hz,
      restrict_read x d S hS hAb anchor I C covers base base_zero base_add dichotomy s p z hz]
    rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationRestrictedCore
