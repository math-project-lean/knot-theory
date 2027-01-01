import P053E29OriginalRestrictedCore
import P043RotationRankOneCore

/-! The exact all-centre restriction preserves the original global finite
signed condition. Both directions therefore act on the literal preserved
P039 signed native source cores, with no new equivariance hypothesis. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function Filter Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationRestrictedCore
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open P037OriginalFlat P037NativeAtlas P043RotationNativeCoordinates P039FlatSignedSource
open P043QuotientAtlasAllRefinement

universe u v w r
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (D26 : GG26Data x d S hS hAb anchor)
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
local notation "Old" q => OrderedCore x d S hS hAb anchor I C covers q
local notation "Small" q => OrderedCore x d S hS hAb anchor I Cs cv q

theorem restrict_signed {q : ℕ} (s : Old q)
    (hs : OrderedSigned x d S hS hAb anchor D26 I C covers base s) :
    OrderedSigned x d S hS hAb anchor D26 I Cs cv base
      (restrict x d S hS hAb anchor I C covers base base_zero base_add dichotomy s) := by
  intro k p r z hz v
  erw [restrict_read x d S hS hAb anchor I C covers base base_zero base_add dichotomy s r _
      ((Cs r).map_source hz.2),
    restrict_read x d S hS hAb anchor I C covers base base_zero base_add dichotomy s p z hz.1.1]
  exact hs k p.1 r.1 z
    (arrow_source I C base base_zero base_add dichotomy k p r z hz) v

theorem lift_signed {q : ℕ} (s : Small q)
    (hs : OrderedSigned x d S hS hAb anchor D26 I Cs cv base s) :
    OrderedSigned x d S hS hAb anchor D26 I C covers base
      (lift x d S hS hAb anchor I C covers base base_zero base_add dichotomy s) := by
  intro k i j z hz v
  let p := pointIndex I C i z hz.1.1
  let r := pointIndex I C j (globalDeckChange I C base k i j z) ((C j).map_source hz.2)
  have hp : z∈(Cs p).target := pointIndex_target I C base base_zero base_add dichotomy i z hz.1.1
  have hr : globalDeckChange I C base k i j z∈(Cs r).target :=
    pointIndex_target I C base base_zero base_add dichotomy j _ ((C j).map_source hz.2)
  have hpr : z∈(globalDeckChange I Cs base k p r).source := by
    refine ⟨⟨hp,mem_univ _⟩,?_⟩
    have hh := (Cs r).map_target hr
    change (C j).symm (C j (base k ((C i).symm z)))∈(Cs r).source at hh
    erw [(C j).left_inv hz.2] at hh
    exact hh
  have hh := hs k p r z hpr v
  erw [←lift_read x d S hS hAb anchor I C covers base base_zero base_add dichotomy s r _ hr,
    ←lift_read x d S hS hAb anchor I C covers base base_zero base_add dichotomy s p z hp] at hh
  exact hh

local notation "OS" => SignedCore x d S hS hAb anchor D26 I C covers base
local notation "SS" => SignedCore x d S hS hAb anchor D26 I Cs cv base

def restrictSigned (s : OS) : SS :=
  P043RotationRankOneCore.signed x d S hS hAb anchor D26 I Cs cv base
    (restrict x d S hS hAb anchor I C covers base base_zero base_add dichotomy
      (signedInclusion x d S hS hAb anchor D26 I C covers base s))
    (restrict_signed x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy _
      (signedInclusion_signed x d S hS hAb anchor D26 I C covers base s))

def liftSigned (s : SS) : OS :=
  P043RotationRankOneCore.signed x d S hS hAb anchor D26 I C covers base
    (lift x d S hS hAb anchor I C covers base base_zero base_add dichotomy
      (signedInclusion x d S hS hAb anchor D26 I Cs cv base s))
    (lift_signed x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy _
      (signedInclusion_signed x d S hS hAb anchor D26 I Cs cv base s))

theorem restrictSigned_read (s : OS) (p : Index I C) (z : NativeE m)
    (hz : z∈(Cs p).target) (v : Fin 1→ NativeE m) :
    (restrictSigned x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy s).val.val p z v=
      s.val.val p.1 z v := by
  erw [P043RotationRankOneCore.core_slots]
  rw [restrict_read x d S hS hAb anchor I C covers base base_zero base_add dichotomy _ p z hz]
  rfl

theorem liftSigned_read (s : SS) (p : Index I C) (z : NativeE m)
    (hz : z∈(Cs p).target) (v : Fin 1→ NativeE m) :
    (liftSigned x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy s).val.val p.1 z v=
      s.val.val p z v := by
  erw [P043RotationRankOneCore.core_slots]
  rw [lift_read x d S hS hAb anchor I C covers base base_zero base_add dichotomy _ p z hz]
  rfl

def signedEquivalence : OS ≃ₗ[ℝ] SS where
  toFun := restrictSigned x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy
  invFun := liftSigned x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy
  left_inv s := by
    apply Subtype.ext
    apply NativeCompactCore.ext_on
    intro i z hz
    let p := pointIndex I C i z hz
    have hp := pointIndex_target I C base base_zero base_add dichotomy i z hz
    apply ContinuousAlternatingMap.ext
    intro v
    erw [liftSigned_read x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy _ p z hp,
      restrictSigned_read x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy s p z hp]
    rfl
  right_inv s := by
    apply Subtype.ext
    apply NativeCompactCore.ext_on
    intro p z hz
    apply ContinuousAlternatingMap.ext
    intro v
    rw [restrictSigned_read x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy _ p z hz,
      liftSigned_read x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy s p z hz]
  map_add' s t := by
    apply Subtype.ext
    apply NativeCompactCore.ext_on
    intro p z hz
    apply ContinuousAlternatingMap.ext
    intro v
    change (restrictSigned x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy (s+t)).val.val p z v=
      (restrictSigned x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy s).val.val p z v+
      (restrictSigned x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy t).val.val p z v
    rw [restrictSigned_read x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy (s+t) p z hz,
      restrictSigned_read x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy s p z hz,
      restrictSigned_read x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy t p z hz]
    rfl
  map_smul' c s := by
    apply Subtype.ext
    apply NativeCompactCore.ext_on
    intro p z hz
    apply ContinuousAlternatingMap.ext
    intro v
    change (restrictSigned x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy (c • s)).val.val p z v=
      c • (restrictSigned x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy s).val.val p z v
    rw [restrictSigned_read x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy (c • s) p z hz,
      restrictSigned_read x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy s p z hz]
    rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationRestrictedCore
