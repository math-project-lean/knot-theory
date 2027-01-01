import PrimalTransport
import WeightRead

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option maxRecDepth 8500

open Set
open Filter
open Topology
open scoped ContDiff BigOperators Topology

namespace Knot036.Chart

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets
open P038NativePacket
open P053.DeckReconstruction

universe u v w

variable {M : Type u} [TopologicalSpace M] [T2Space M]
  (A : NativeAtlasData M) (AL : NativeAtlasLaws A)
  (V : A.Chart → Type v) [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  (B : NativeAdjointData A V) (hB : NativeAdjointLaws A AL V B)
  (g : NativeMetricData A) (C : ∀ i, A.Model → A.Model →L[ℝ] V i →L[ℝ] V i)
  (H : NativeHodgeTwoData A V)

local notation "F0" => (fun j => NativeOrdered A.dimension 0 (V j))
local notation "F1" => (fun j => NativeOrdered A.dimension 1 (V j))
local notation "F2" => (fun j => NativeAlternating A.dimension 2 (V j))
local notation "FT" => (fun j => F0 j × F2 j)
local notation "R0" => (GG29Construction.orderedData A V B 0).toNativeLinearTransport
local notation "R1" => (GG29Construction.orderedData A V B 1).toNativeLinearTransport
local notation "Ra" => GG29Construction.alternatingData A V B 2
local notation "R2" => (Ra).toNativeLinearTransport
local notation "RT" => _root_.P038.NativeProductTransport.transport A F0 F2 R0 R2
local notation "Conn" => P053.DeckConnection.actualConnection A V g C

private def liftScalar (i : A.Chart) :
    (V i × F2 i) →ₗ[ℝ] FT i where
  toFun p := ((continuousMultilinearCurryFin0 ℝ A.Model (V i)).symm p.1, p.2)
  map_add' p q :=
    Prod.ext ((continuousMultilinearCurryFin0 ℝ A.Model (V i)).symm.map_add p.1 q.1) rfl
  map_smul' c p :=
    Prod.ext ((continuousMultilinearCurryFin0 ℝ A.Model (V i)).symm.map_smul c p.1) rfl

private theorem covariant_sum (i : A.Chart) (z : A.Model)
    {κ : Type w} (p : κ → A.Model → F1 i) (J : Finset κ)
    (hp : ∀ k ∈ J, DifferentiableAt ℝ (p k) z) :
    orderedCovariantTensor (Conn) i (fun y => ∑ k ∈ J, p k y) z =
      ∑ k ∈ J, orderedCovariantTensor (Conn) i (p k) z := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty, zero_smul] using
      (orderedCovariantTensor_smul (Conn) i (fun _ => (0 : F1 i)) z
        (differentiableAt_const _) (0 : ℝ))
  | insert k J hk ih =>
    have hHead := hp k (Finset.mem_insert_self _ _)
    have hTail (j : κ) (hj : j ∈ J) := hp j (Finset.mem_insert_of_mem hj)
    have hTailSum := DifferentiableAt.fun_sum hTail
    have hAdd := orderedCovariantTensor_add (Conn) i (p k)
      (fun y => ∑ j ∈ J, p j y) z hHead hTailSum
    simpa only [Finset.sum_insert hk] using
      hAdd.trans (congrArg (fun t : NativeOrdered A.dimension 2 (V i) =>
        orderedCovariantTensor (Conn) i (p k) z + t) (ih hTail))


include AL hB in
theorem primal_average (hH : NativeHodgeTwoLaws A V B (Ra) H)
    (hsm : ∀ a, ContDiffOn ℝ ∞ ((R1).overlap a) (A.arrowDomain a))
    (i : A.Chart) (z : A.Model) (hz : z ∈ A.domain i)
    (f : A.Model → F1 i) (hf : ContDiffOn ℝ ∞ f (A.domain i))
    (hCd : ∀ (k : ZMod (A.order i)) (w : A.Model) (a : V i), B.deck i k (C i z w a) =
      C i (A.deck i k z) (A.deckDerivative i k z w) (B.deck i k a)) :
    primal_field A V g C H i (average A F1 R1 i f) z =
      average A FT RT i (primal_field A V g C H i f) z := by
  classical
  letI : NeZero (A.order i) := ⟨(A.order_pos i).ne'⟩
  let p (k : ZMod (A.order i)) := pull A F1 R1 i k f
  let r := (A.order i : ℝ)⁻¹
  let D := primal_field A V g C H i
  let L := (liftScalar A V i).comp (Knot036.Cutoff.project g H i z)
  have hLaws := GG29Construction.orderedLaws A AL V B hB 1
  have hTarget := _root_.P038.NativeProductTransport.laws A AL F0 F2 R0 R2
    (GG29Construction.orderedLaws A AL V B hB 0)
    (GG29Construction.alternatingLaws A AL V B hB 2)
  have hNear := (A.domain_open i).mem_nhds hz
  have hPullSmooth (k : ZMod (A.order i)) : ContDiffOn ℝ ∞ (p k) (A.domain i) :=
    pull_smooth A AL F1 R1 hLaws hsm i k f hf
  have hPull (k : ZMod (A.order i)) : D (p k) z = pull A FT RT i k (D f) z := by
    have hForward (y : A.Model) (hy : y ∈ A.domain i) :
        f (A.deck i k y) = (R1).deck i k y (p k y) :=
      (forward_backward A AL F1 R1 hLaws i k y hy (f (A.deck i k y))).symm
    have hTransport := primal_transport A AL V B g C H hH i k z hz (p k) f
      (hPullSmooth k) hf hForward (hCd k)
    have hBack := congrArg ((RT).deck i (-k) (A.deck i k z)) hTransport
    exact (backward_forward A AL FT RT hTarget i k z hz (D (p k) z)).symm.trans hBack.symm
  have hGerm : average A F1 R1 i f =ᶠ[𝓝 z]
      (fun y => r • ∑ k : ZMod (A.order i), p k y) := by
    filter_upwards [hNear] with y hy
    simp only [average, if_pos hy, averageRaw] <;> rfl
  have hDiff (k : ZMod (A.order i)) : DifferentiableAt ℝ (p k) z :=
    ((hPullSmooth k).contDiffAt hNear).differentiableAt (by simp)
  have hDiffSum : DifferentiableAt ℝ (fun y => ∑ k : ZMod (A.order i), p k y) z :=
    DifferentiableAt.fun_sum (fun k _ => hDiff k)
  have hJetGerm := orderedCovariantTensor_congr_germ (Conn) i _ _ z hGerm.eq_of_nhds hGerm
  have hJetScale := orderedCovariantTensor_smul (Conn) i
    (fun y => ∑ k : ZMod (A.order i), p k y) z hDiffSum r
  have hJetSum := covariant_sum A V g C i z p Finset.univ (fun k _ => hDiff k)
  have hJet := hJetGerm.trans (hJetScale.trans
    (congrArg (fun t : NativeOrdered A.dimension 2 (V i) => r • t) hJetSum))
  have hAverage : D (average A F1 R1 i f) z = r • ∑ k : ZMod (A.order i), D (p k) z := by
    change L (orderedCovariantTensor (Conn) i (average A F1 R1 i f) z) =
      r • ∑ k : ZMod (A.order i), L (orderedCovariantTensor (Conn) i (p k) z)
    rw [hJet, map_smul, map_sum]
  calc
    _ = r • ∑ k : ZMod (A.order i), D (p k) z := hAverage
    _ = r • ∑ k : ZMod (A.order i), pull A FT RT i k (D f) z :=
      congrArg (fun t : FT i => r • t) (Finset.sum_congr rfl (fun k _ => hPull k))
    _ = _ := by simp only [average, if_pos hz, averageRaw] <;> rfl

#print axioms primal_average
end Knot036.Chart
