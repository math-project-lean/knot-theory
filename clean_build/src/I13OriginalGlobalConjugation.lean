import I13OriginalCovariantCore
import I13OriginalTargetProjection
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.I13PhysicalDistributionEquivalences

/-! Global original compact-core gauge/SD operator. The input connection is
the same actual connection used by I02/I03. Its derivative is first constructed
as a full-native core, then projected to the genuine scalar/alternating SD
target. No operator or its descent is supplied as an extra hypothesis. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1000000
open scoped ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace I13OriginalGlobalConjugation
open NativeCompactCore NativeFiniteJets NativePositiveWeights I13OriginalCovariantCore
open KnotHolonomy.P007I13.TargetProjection
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M]
variable {A : NativeAtlasData M} (L : NativeAtlasLaws A)
variable {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℝ (V i)]
variable {B : NativeAdjointData A V} (BL : NativeAdjointLaws A L V B)
variable (C : LocalConnectionCoefficients A V) (g : NativeMetricData A)
  (hA : ∀ i, ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
  (hΓ : ∀ i, ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i))
  (hCov : ActualFirstCovariantArrowLaw B C)
  (R0 : NativeOrderedTensorData A V B 0) (R1 : NativeOrderedTensorData A V B 1)
  (R2 : NativeOrderedTensorData A V B 2) (Ra : NativeAlternatingTensorData A V B 2)
  (H : NativeHodgeTwoData A V) (HL : NativeHodgeTwoLaws A V B Ra H)
local notation "Src" => ActualNativeCores.Source A V B R1
local notation "Tgt" => ActualNativeCores.Target A V B Ra H R0

def targetRead (t : Tgt) (i : A.Chart) (x : A.Model) :
    V i × NativeAlternating A.dimension 2 (V i) :=
  (t.1.val i x Fin.elim0, t.2.val.val i x)

theorem targetRead_weight (w : BaseWeight A) (t : Tgt) (i : A.Chart) (x : A.Model) :
    targetRead R0 Ra H (targetEquiv R0 Ra H w t) i x =
      w.val (A.projection i x) • targetRead R0 Ra H t i x := rfl

theorem targetRead_inverse_weight (w : BaseWeight A) (t : Tgt) (i : A.Chart) (x : A.Model) :
    targetRead R0 Ra H ((targetEquiv R0 Ra H w).symm t) i x =
      (w.val (A.projection i x))⁻¹ • targetRead R0 Ra H t i x := rfl

/-- Negative metric gauge trace and the original unaveraged alternation
followed by the same Hodge projection, globally on the original core. -/
def gaugeCore : Src →ₗ[ℝ] Tgt :=
  (targetProjection g R0 R2 Ra H HL).comp
    (firstCovariantLinear (L := L) (BL := BL) (C := C) (hA := hA)
      (hΓ := hΓ) (hCov := hCov) (Rq := R1) (Rn := R2))

local notation "Q" => gaugeCore L BL C g hA hΓ hCov R0 R1 R2 Ra H HL

theorem gaugeCore_read (s : Src) (i : A.Chart) (x : A.Model) (hx : x ∈ A.domain i) :
    targetRead R0 Ra H (Q s) i x = chartGaugeCore g H C R1 s i x := by
  change gaugeTraceSD g H i x (firstCovariantFamily (C := C) (Rq := R1) s i x) = _
  rw [firstCovariantFamily_on (C := C) (Rq := R1) s i x hx]
  rfl

def conjugatedGaugeCore (w : BaseWeight A) : Src →ₗ[ℝ] Tgt :=
  (targetEquiv R0 Ra H w).symm.toLinearMap.comp
    ((Q).comp (coreEquiv R1.toNativeLinearTransport w).toLinearMap)

local notation "Qw" => conjugatedGaugeCore L BL C g hA hΓ hCov R0 R1 R2 Ra H HL

theorem conjugatedGaugeCore_global (w : BaseWeight A) (s : Src) :
    Qw w s = (targetEquiv R0 Ra H w).symm
      (Q (coreEquiv R1.toNativeLinearTransport w s)) := rfl

theorem conjugatedGaugeCore_read (w : BaseWeight A) (s : Src)
    (i : A.Chart) (x : A.Model) (hx : x ∈ A.domain i) :
    targetRead R0 Ra H (Qw w s) i x =
      (w.val (A.projection i x))⁻¹ •
        chartGaugeCore g H C R1 (coreEquiv R1.toNativeLinearTransport w s) i x := by
  rw [conjugatedGaugeCore_global, targetRead_inverse_weight,
    gaugeCore_read L BL C g hA hΓ hCov R0 R1 R2 Ra H HL _ i x hx]

theorem conjugatedGaugeCore_logCorrection (w : BaseWeight A) (s : Src)
    (i : A.Chart) (x : A.Model) (hx : x ∈ A.domain i) :
    targetRead R0 Ra H (Qw w s) i x = chartGaugeCore g H C R1 s i x +
      gaugeTraceSD g H i x (logCorrection C R1 w s i x) := by
  rw [conjugatedGaugeCore_read L BL C g hA hΓ hCov R0 R1 R2 Ra H HL w s i x hx]
  exact chartGaugeCore_conjugated g H C R1 w s i x

theorem conjugatedGaugeCore_logDerivative (w : BaseWeight A) (s : Src)
    (i : A.Chart) (x : A.Model) (hx : x ∈ A.domain i) (z : Fin 2 → A.Model) :
    logCorrection C R1 w s i x z =
      ((w.val (A.projection i x))⁻¹ *
        fderiv ℝ (fun y => w.val (A.projection i y)) x (z 0)) •
          s.val i x (Fin.tail z) := logCorrection_apply C R1 w s i x hx z

theorem conjugatedGaugeCore_deck (w : BaseWeight A) (s : Src)
    (i : A.Chart) (d : ZMod (A.order i)) (x : A.Model) (hx : x ∈ A.domain i) :
    ((Qw w s).1.val i (A.deck i d x) =
      R0.toNativeLinearTransport.deck i d x ((Qw w s).1.val i x)) ∧
    ((Qw w s).2.val.val i (A.deck i d x) =
      Ra.toNativeLinearTransport.deck i d x ((Qw w s).2.val.val i x)) :=
  ⟨(Qw w s).1.property.2.1.1 i d x hx, (Qw w s).2.val.property.2.1.1 i d x hx⟩

theorem conjugatedGaugeCore_overlap (w : BaseWeight A) (s : Src)
    (a : A.Arrow) (x : A.Model) (hx : x ∈ A.arrowDomain a) :
    ((Qw w s).1.val (A.targetChart a) (A.arrow a x) =
      R0.toNativeLinearTransport.overlap a x ((Qw w s).1.val (A.sourceChart a) x)) ∧
    ((Qw w s).2.val.val (A.targetChart a) (A.arrow a x) =
      Ra.toNativeLinearTransport.overlap a x ((Qw w s).2.val.val (A.sourceChart a) x)) :=
  ⟨(Qw w s).1.property.2.1.2 a x hx, (Qw w s).2.val.property.2.1.2 a x hx⟩

theorem conjugatedGaugeCore_smooth (w : BaseWeight A) (s : Src) :
    Smooth A (fun i => NativeOrdered A.dimension 0 (V i)) (Qw w s).1.val ∧
      Smooth A (fun i => NativeAlternating A.dimension 2 (V i)) (Qw w s).2.val.val :=
  ⟨(Qw w s).1.property.1, (Qw w s).2.val.property.1⟩

theorem conjugatedGaugeCore_compactSupport (w : BaseWeight A) (s : Src) :
    CompactlySupported A (fun i => NativeOrdered A.dimension 0 (V i)) (Qw w s).1.val ∧
      CompactlySupported A (fun i => NativeAlternating A.dimension 2 (V i)) (Qw w s).2.val.val :=
  ⟨(Qw w s).1.property.2.2.1, (Qw w s).2.val.property.2.2.1⟩

theorem conjugatedGaugeCore_selfDual (w : BaseWeight A) (s : Src)
    (i : A.Chart) (x : A.Model) (hx : x ∈ A.domain i) :
    H.star i x ((Qw w s).2.val.val i x) = (Qw w s).2.val.val i x :=
  (Qw w s).2.property i x hx

#print axioms gaugeCore
#print axioms conjugatedGaugeCore
#print axioms conjugatedGaugeCore_logCorrection
#print axioms conjugatedGaugeCore_deck
#print axioms conjugatedGaugeCore_overlap
end I13OriginalGlobalConjugation
end KnotHolonomy.ContractRevision20261117.SourceForward0306
