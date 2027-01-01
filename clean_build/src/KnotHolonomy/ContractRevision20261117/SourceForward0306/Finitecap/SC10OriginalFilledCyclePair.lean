import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC10RegularizedClosedCycleReadback
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC10ClosedRegularizationConsumesSC08
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC10ClosedRepresentativeCancellation
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC10FilledProductAdditivity
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC10ZeroExtensionWedgeTrace
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 410000
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC10
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SC01 SC02 SC03 SC07 SC08 SC04
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

local notation "Vc" => (fun k : ℕ => (OmegaC x d n hn k : Type))
local instance sc10CyclePaircG : ∀ k, AddCommGroup (Vc k) := SC01.compactGroups x d n hn
local instance sc10CyclePaircM : ∀ k, Module ℂ (Vc k) := SC01.compactModules x d n hn
local notation "Vr" => (fun k : ℕ => (Erel x d n hn k : Type))
local instance sc10CyclePairrG : ∀ k, AddCommGroup (Vr k) := SC01.relativeGroups x d n hn
local instance sc10CyclePairrM : ∀ k, Module ℂ (Vr k) := SC01.relativeMods x d n hn
local notation "Vo" => (fun k : ℕ => (OmegaO x d n hn k : Type))
local instance sc10CyclePairoG : ∀ k, AddCommGroup (Vo k) := SC01.ordinaryGroups x d n hn
local instance sc10CyclePairoM : ∀ k, Module ℂ (Vo k) := SC01.ordinaryModules x d n hn
local notation "Vf" => (fun k : ℕ => (OmegaF x d n hn k : Type))
local instance sc10CyclePairfG : ∀ k, AddCommGroup (Vf k) := SC01.filledGroups x d n hn
local instance sc10CyclePairfM : ∀ k, Module ℂ (Vf k) := SC01.filledMods x d n hn


local instance sc10CyclePairCyRG (k : ℕ) : AddCommGroup ↥(Cycles (V:=Vr) (dRel x d n hn) k) :=
  (Cycles (V:=Vr) (dRel x d n hn) k).addCommGroup
local instance sc10CyclePairCyRM (k : ℕ) : Module ℂ ↥(Cycles (V:=Vr) (dRel x d n hn) k) :=
  (Cycles (V:=Vr) (dRel x d n hn) k).module
local instance sc10CyclePairHRG (k : ℕ) : AddCommGroup (HRel x d n hn k) := by
  change AddCommGroup (↥(Cycles (V:=Vr) (dRel x d n hn) k) ⧸ _)
  infer_instance
local instance sc10CyclePairHRM (k : ℕ) : Module ℂ (HRel x d n hn k) := by
  change Module ℂ (↥(Cycles (V:=Vr) (dRel x d n hn) k) ⧸ _)
  infer_instance



local notation "dr" => (dRel x d n hn)
local notation "df" => (dFilled x d n hn)
local notation "dc" => (dCompact x d n hn)
local notation "do_" => (dOrdinary x d n hn)
local notation "Br" => (Boundaries (V:=Vr) dr (dRel_sq x d n hn))
local notation "Bf" => (Boundaries (V:=Vf) df (dFilled_sq x d n hn))
local notation "Bc" => (Boundaries (V:=Vc) dc (dCompact_sq x d n hn))
local notation "Bo" => (Boundaries (V:=Vo) do_ (ordinary_D_squared x d n hn))
local notation "res" => (filledInteriorRestriction x d n hn)
local notation "r" => (regularizeCompact x d n hn)

open Set Manifold
open scoped ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SC09
local notation "IF" => 𝓡∂ 4
local notation "A" => (actualSC08Data x d n hn).chain
local notation "Zr" => (fun k (a : Vr k) => zeroExtendRelative x d n hn k (r k a))
local notation "TF" => (actualSC09 x d n hn).TF

theorem originalFilledFirstValue_zeroDegree_regularized
    (a : Vr 0) (b : Vf 4) (ha : dr 0 a = 0) :
    originalFilledFirstValue x d n hn 0 (Zr 0 a) b =
      originalFilledFirstValue x d n hn 0 a b := by
  have H := LinearMap.congr_fun (A).relative_homotopy.degreeZero a
  change Zr 0 a - a = (A).relative_homotopy.lower 0 (dr 0 a) at H
  rw [ha,map_zero] at H
  rw [sub_eq_zero.mp H]

theorem originalFilledFirstValue_succDegree_regularized (i : Fin 4)
    (a : Vr (i.val+1)) (b : Vf (3-i.val)) (ha : dr (i.val+1) a = 0)
    (hb : df (3-i.val) b = 0) : by
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    exact originalFilledFirstValue x d n hn i.succ (Zr (i.val+1) a) (leftExactReindex IF i b) =
      originalFilledFirstValue x d n hn i.succ a (leftExactReindex IF i b) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  obtain ⟨P,_,hP⟩ := closed_input_compact_regularization x d n hn i.val a ha
  change (Zr (i.val+1) a).val - a.val = (dr i.val P).val at hP
  have hsum := sub_eq_iff_eq_add.mp hP
  have hzero := filledFirstProduct_leftExact_trace_zero x d n hn i P b hb
  let b' := leftExactReindex IF i b
  change originalMixedScale n * TF (originalFilledFirstProduct x d n hn i.succ
    (Zr (i.val+1) a).val b') = originalMixedScale n * TF (originalFilledFirstProduct x d n hn i.succ a.val b')
  rw [hsum]
  unfold originalFilledFirstProduct
  rw [smoothFirstConj_add,filledWedgeFour_add_left,map_add]
  change originalMixedScale n *
    (TF (originalFilledFirstProduct x d n hn i.succ (df i.val P.val) b') +
     TF (originalFilledFirstProduct x d n hn i.succ a.val b')) = _
  rw [hzero,zero_add]
  rfl

theorem originalFilledFirstValue_regularized (p : Fin 5) (a : Vr p.val)
    (b : Vf (4-p.val)) (ha : dr p.val a = 0) (hb : df (4-p.val) b = 0) :
    originalFilledFirstValue x d n hn p (Zr p.val a) b =
      originalFilledFirstValue x d n hn p a b := by
  fin_cases p
  · exact originalFilledFirstValue_zeroDegree_regularized x d n hn a b ha
  · exact originalFilledFirstValue_succDegree_regularized x d n hn 0 a b ha hb
  · exact originalFilledFirstValue_succDegree_regularized x d n hn 1 a b ha hb
  · exact originalFilledFirstValue_succDegree_regularized x d n hn 2 a b ha hb
  · exact originalFilledFirstValue_succDegree_regularized x d n hn 3 a b ha hb

/-- On the original relative and filled cycles the normalized pairing is
exactly the literal finite oriented-chart integral of the first-conjugated
filled wedge. The relative prism contributes only an actual Stokes null term. -/
theorem regularizedRelativeMixed_eq_originalFilledFirstValue (p : Fin 5)
    (a : Cycles (V:=Vr) dr p.val) (b : Cycles (V:=Vf) df (4-p.val)) :
    regularizedRelativeMixed x d n hn p ((Br p.val).mkQ a) ((Bf (4-p.val)).mkQ b) =
      originalFilledFirstValue x d n hn p a.val b.val := by
  exact (regularizedRelativeMixed_on_cycles x d n hn p a b).trans
    ((originalFilledFirstValue_Z x d n hn p (r p.val a.val) b.val).symm.trans
      (originalFilledFirstValue_regularized x d n hn p a.val b.val
        (LinearMap.mem_ker.mp a.property) (LinearMap.mem_ker.mp b.property)))

#print axioms regularizedRelativeMixed_eq_originalFilledFirstValue
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC10
