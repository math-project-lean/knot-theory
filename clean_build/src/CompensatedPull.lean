import RawTimeMove
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 10000
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 290000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold
namespace Knot036.Atlas
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open P037OriginalFlat P037NativeAtlas NativeCompactCore
universe u v w r

variable {n : ℕ} [NeZero n]
  {M : Type v} [TopologicalSpace M] [T2Space M]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type r} [TopologicalSpace H] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} {m : ℕ} {ι : Type v}
  {C : ι → PartialDiffeomorph I 𝓘(ℝ, NativeE m) M (NativeE m) ∞}
  {base : ZMod n → Diffeomorph I I M M ∞}


open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects EndpointIndexContracts
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts

open Knot036.Cylinder
open P043N01

structure Times (C : ι → PartialDiffeomorph I 𝓘(ℝ, NativeE m) M (NativeE m) ∞)
    (base : ZMod n → Diffeomorph I I M M ∞) where
  move : ℝ → Move C base
  time : M → ℝ
  cont : Continuous time
  smooth : ∀ i, ContDiffOn ℝ ∞ (fun z => time ((C i).symm z)) (C i).target
  constant : ∀ k p, time (base k p) = time p
  add : ∀ a p, time ((move a).h p) = time p + a
  relabel_zero : ∀ i, (move 0).r i = i
  relabel_add : ∀ a b i, (move b).r ((move a).r i) = (move (a+b)).r i

namespace Times
variable (Z : Times C base)
  (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (D26 : GG26Data x d S hS hAb anchor)
  (cov : ∀ p : M, ∃ i, p ∈ (C i).source) (q : ℕ) (γ δ : ℝ)
local notation "Phys" => physicalCore x d S hS hAb anchor D26 I C cov base q

def shiftMap (a : ℝ) : (Phys) →ₗ[ℝ] (Phys) :=
  (physicalScalarMultiplication x d S hS hAb anchor D26 I C cov base
    (fun y => shift γ δ a (Z.time y)) (fun i => (shift_smooth γ δ a).comp_contDiffOn (Z.smooth i))
    (fun k p => congrArg (shift γ δ a) (Z.constant k p)) q).comp
    ((Z.move a).pullLinear x d S hS hAb anchor D26 cov q)

local notation "U" => Z.shiftMap x d S hS hAb anchor D26 cov q γ δ
local notation "v" => Z.time

private theorem one_alt (b : NativeAlternating m q (InitialFibre x d S hS hAb anchor)) :
    (1:ℝ) • b = b := by
  apply ContinuousAlternatingMap.ext
  intro t
  change (1:ℝ) • (b t) = b t
  exact one_smul ℝ _
private theorem prod_alt (r s : ℝ) (b : NativeAlternating m q (InitialFibre x d S hS hAb anchor)) :
    r • (s • b) = (r*s) • b := by
  apply ContinuousAlternatingMap.ext
  intro t
  change r • s • b t = (r*s) • b t
  exact smul_smul _ _ _
private theorem zero_alt (c : ℝ) :
    c • (0 : NativeAlternating m q (InitialFibre x d S hS hAb anchor)) = 0 := by
  apply ContinuousAlternatingMap.ext
  intro t
  change c • (0 : InitialFibre x d S hS hAb anchor) = 0
  exact smul_zero _

theorem shift_read (a : ℝ) (s : Phys) (i : ι) (z : NativeE m) :
    ((U) a s).val.val i z =
      shift γ δ a (v ((C i).symm z)) • s.val.val ((Z.move a).r i) z := rfl

theorem shift_zero (s : Phys) : (U) 0 s = s := by
  refine Subtype.ext (Subtype.ext ?_)
  funext i z
  rw [Z.shift_read,Z.relabel_zero]
  rw [show shift γ δ 0 (v ((C i).symm z)) = 1 by simp [shift]]
  exact one_alt (m:=m) x d S hS hAb anchor q _

theorem shift_sum (a b : ℝ) (s : Phys) : (U) a ((U) b s) = (U) (a+b) s := by
  refine Subtype.ext (Subtype.ext ?_)
  funext i z
  rw [Z.shift_read,Z.shift_read,Z.shift_read,Z.relabel_add,(Z.move a).proj,Z.add,prod_alt (m:=m) x d S hS hAb anchor q,
    shift_add]

theorem shift_cancel (a : ℝ) (s : Phys) : (U) a ((U) (-a) s) = s := by
  rw [Z.shift_sum,add_neg_cancel,Z.shift_zero]

def shiftEquiv (a : ℝ) : (Phys) ≃ₗ[ℝ] (Phys) where
  toLinearMap := (U) a
  invFun := (U) (-a)
  left_inv s := by change (U) (-a) ((U) a s) = s; rw [Z.shift_sum,neg_add_cancel,Z.shift_zero]
  right_inv s := Z.shift_cancel x d S hS hAb anchor D26 cov q γ δ a s

theorem shifted_weight (a : ℝ) (s : Phys) (i : ι) (z : NativeE m) :
    signedCylinderValue γ δ (-δ) (v ((C i).symm z)) • ((U) a s).val.val i z =
      Real.exp (δ*a) • (signedCylinderValue γ δ (-δ) (v ((C ((Z.move a).r i)).symm z)) •
        s.val.val ((Z.move a).r i) z) := by
  rw [Z.shift_read,prod_alt (m:=m) x d S hS hAb anchor q,prod_alt (m:=m) x d S hS hAb anchor q,(Z.move a).proj,Z.add,shift_weight]

theorem time_support (s : Phys) :
    ∃ r : ℝ, ∀ i (z : NativeE m), z ∈ (C i).target →
      r < |v ((C i).symm z)| → s.val.val i z = 0 := by
  obtain ⟨K,hK,h⟩ := core_compactlySupported s.val
  obtain ⟨r,hr⟩ := (hK.image Z.cont.abs).bddAbove
  refine ⟨r,?_⟩
  intro i z hz hlt
  apply h i z hz
  exact fun hy => (lt_irrefl r) (hlt.trans_le (hr ⟨(C i).symm z,hy,rfl⟩))

theorem escape (s : Phys) (b : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∀ i (z : NativeE m), z ∈ (C i).target →
      v ((C i).symm z) ≤ b → ((U) (-(k:ℝ)) s).val.val i z = 0 := by
  obtain ⟨r,hr⟩ := Z.time_support x d S hS hAb anchor D26 cov q s
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (r+b))] with k hk
  intro i z hz hz'
  rw [Z.shift_read, hr _ z]
  · exact zero_alt (m:=m) x d S hS hAb anchor q _
  · rw [(Z.move _).target]; exact hz
  · rw [(Z.move _).proj,Z.add]
    exact lt_of_lt_of_le (by linarith only [hk,hz']) (neg_le_abs _)

theorem escape_inverse (s : Phys) (b : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∀ i (z : NativeE m), z ∈ (C i).target →
      b ≤ v ((C i).symm z) → ((U) (k:ℝ) s).val.val i z = 0 := by
  obtain ⟨r,hr⟩ := Z.time_support x d S hS hAb anchor D26 cov q s
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (r-b))] with k hk
  intro i z hz hz'
  rw [Z.shift_read,hr _ z]
  · exact zero_alt (m:=m) x d S hS hAb anchor q _
  · rw [(Z.move _).target]; exact hz
  · rw [(Z.move _).proj,Z.add]
    exact lt_of_lt_of_le (by linarith only [hk,hz']) (le_abs_self _)

#print axioms shiftMap
#print axioms shiftEquiv
#print axioms shifted_weight
#print axioms time_support
#print axioms escape
#print axioms escape_inverse
end Times
end Knot036.Atlas
end
