import I13OriginalGlobalConjugation
import I13OriginalOperatorNormalization

/-! Ordinary and normalized conventions of the constructed actual global
core operator. The ordinary reference-connection convention has positive
metric trace and unaveraged projected alternation; the original exterior
normalization has negative trace and sqrt(2) times that alternating slot.
This is a normalization of the already constructed derivative, not an
identification with the arbitrary rough-background graph of ASDLinearization.
The latter graph and its bounded extension belong to A12/A13. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
open scoped ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace I13OriginalNormalizedConjugation
open NativeCompactCore NativeFiniteJets NativeInvariantSmoothing NativePositiveWeights
open I13OriginalGlobalConjugation
open KnotHolonomy.P007I13.GaugeTrace KnotHolonomy.P007I13.OperatorNormalization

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
local notation "Q" => gaugeCore L BL C g hA hΓ hCov R0 R1 R2 Ra H HL
local notation "Qw" => conjugatedGaugeCore L BL C g hA hΓ hCov R0 R1 R2 Ra H HL

local instance selfDualAddComm : AddCommGroup (ActualNativeCores.SelfDual A V B Ra H) :=
  inferInstance

local instance selfDualModule : Module ℝ (ActualNativeCores.SelfDual A V B Ra H) :=
  inferInstance

theorem scalarFlip_inverse_weight (w : BaseWeight A) (t : Tgt) :
    scalarFlip R0 Ra H ((targetEquiv R0 Ra H w).symm t) =
      (targetEquiv R0 Ra H w).symm (scalarFlip R0 Ra H t) :=
  scalarFlip_targetEquiv R0 Ra H (reciprocal w) t

theorem normalizeCore_targetEquiv (w : BaseWeight A) (t : Tgt) :
    NativeExteriorJets.normalizeCore (targetEquiv R0 Ra H w t) =
      targetEquiv R0 Ra H w (NativeExteriorJets.normalizeCore t) := by
  apply Prod.ext
  · change -(coreEquiv R0.toNativeLinearTransport w t.1) =
      coreEquiv R0.toNativeLinearTransport w (-t.1)
    rw [map_neg]
  · change Real.sqrt 2 • sdEquiv Ra H w t.2 = sdEquiv Ra H w (Real.sqrt 2 • t.2)
    exact ((sdEquiv Ra H w).map_smul (Real.sqrt 2) t.2).symm

theorem normalizeCore_inverse_weight (w : BaseWeight A) (t : Tgt) :
    NativeExteriorJets.normalizeCore ((targetEquiv R0 Ra H w).symm t) =
      (targetEquiv R0 Ra H w).symm (NativeExteriorJets.normalizeCore t) :=
  normalizeCore_targetEquiv R0 Ra H (reciprocal w) t

theorem targetRead_scalarFlip (t : Tgt) (i : A.Chart) (x : A.Model) :
    targetRead R0 Ra H (scalarFlip R0 Ra H t) i x =
      (-(targetRead R0 Ra H t i x).1, (targetRead R0 Ra H t i x).2) := rfl

theorem targetRead_normalizeCore (t : Tgt) (i : A.Chart) (x : A.Model) :
    targetRead R0 Ra H (NativeExteriorJets.normalizeCore t) i x =
      (-(targetRead R0 Ra H t i x).1, Real.sqrt 2 • (targetRead R0 Ra H t i x).2) := rfl

def ordinaryCore : Src →ₗ[ℝ] Tgt := (scalarFlip R0 Ra H).toLinearMap.comp Q
local notation "P" => ordinaryCore L BL C g hA hΓ hCov R0 R1 R2 Ra H HL

def normalizedCore : Src →ₗ[ℝ] Tgt := NativeExteriorJets.normalizeCore.comp P
local notation "N" => normalizedCore L BL C g hA hΓ hCov R0 R1 R2 Ra H HL

def conjugatedOrdinaryCore (w : BaseWeight A) : Src →ₗ[ℝ] Tgt :=
  (scalarFlip R0 Ra H).toLinearMap.comp (Qw w)
local notation "Pw" => conjugatedOrdinaryCore L BL C g hA hΓ hCov R0 R1 R2 Ra H HL

def conjugatedNormalizedCore (w : BaseWeight A) : Src →ₗ[ℝ] Tgt :=
  NativeExteriorJets.normalizeCore.comp (Pw w)
local notation "Nw" => conjugatedNormalizedCore L BL C g hA hΓ hCov R0 R1 R2 Ra H HL

theorem conjugatedOrdinaryCore_global (w : BaseWeight A) (s : Src) :
    Pw w s = (targetEquiv R0 Ra H w).symm
      (P (coreEquiv R1.toNativeLinearTransport w s)) :=
  scalarFlip_inverse_weight R0 Ra H w (Q (coreEquiv R1.toNativeLinearTransport w s))

theorem conjugatedNormalizedCore_global (w : BaseWeight A) (s : Src) :
    Nw w s = (targetEquiv R0 Ra H w).symm
      (N (coreEquiv R1.toNativeLinearTransport w s)) := by
  change NativeExteriorJets.normalizeCore (Pw w s) = _
  rw [conjugatedOrdinaryCore_global L BL C g hA hΓ hCov R0 R1 R2 Ra H HL]
  exact normalizeCore_inverse_weight R0 Ra H w (P (coreEquiv R1.toNativeLinearTransport w s))

theorem ordinaryCore_read (s : Src) (i : A.Chart) (x : A.Model) (hx : x ∈ A.domain i) :
    targetRead R0 Ra H (P s) i x =
      (-(chartGaugeCore g H C R1 s i x).1, (chartGaugeCore g H C R1 s i x).2) := by
  change targetRead R0 Ra H (scalarFlip R0 Ra H (Q s)) i x = _
  rw [targetRead_scalarFlip, gaugeCore_read L BL C g hA hΓ hCov R0 R1 R2 Ra H HL s i x hx]

theorem normalizedCore_read (s : Src) (i : A.Chart) (x : A.Model) (hx : x ∈ A.domain i) :
    targetRead R0 Ra H (N s) i x =
      ((chartGaugeCore g H C R1 s i x).1, Real.sqrt 2 • (chartGaugeCore g H C R1 s i x).2) := by
  change targetRead R0 Ra H (NativeExteriorJets.normalizeCore (P s)) i x = _
  rw [targetRead_normalizeCore, ordinaryCore_read L BL C g hA hΓ hCov R0 R1 R2 Ra H HL s i x hx]
  rw [neg_neg]

theorem ordinaryCore_scalar (s : Src) (i : A.Chart) (x : A.Model) (hx : x ∈ A.domain i) :
    (P s).1.val i x Fin.elim0 = metricTrace g i x (orderedCovariantTensor C i (s.val i) x) := by
  have h := congrArg Prod.fst (ordinaryCore_read L BL C g hA hΓ hCov R0 R1 R2 Ra H HL s i x hx)
  change (P s).1.val i x Fin.elim0 = -(-metricTrace g i x (orderedCovariantTensor C i (s.val i) x)) at h
  exact h.trans (neg_neg _)

theorem ordinaryCore_sd (s : Src) (i : A.Chart) (x : A.Model) (hx : x ∈ A.domain i) :
    (P s).2.val.val i x = nativeSelfDualProjection A V H i x
      (realAlternationLinear A.dimension 2 (V i) (orderedCovariantTensor C i (s.val i) x)) :=
  congrArg Prod.snd (ordinaryCore_read L BL C g hA hΓ hCov R0 R1 R2 Ra H HL s i x hx)

theorem normalizedCore_scalar (s : Src) (i : A.Chart) (x : A.Model) (hx : x ∈ A.domain i) :
    (N s).1.val i x Fin.elim0 = -metricTrace g i x (orderedCovariantTensor C i (s.val i) x) :=
  congrArg Prod.fst (normalizedCore_read L BL C g hA hΓ hCov R0 R1 R2 Ra H HL s i x hx)

theorem normalizedCore_sd (s : Src) (i : A.Chart) (x : A.Model) (hx : x ∈ A.domain i) :
    (N s).2.val.val i x = Real.sqrt 2 • nativeSelfDualProjection A V H i x
      (realAlternationLinear A.dimension 2 (V i) (orderedCovariantTensor C i (s.val i) x)) :=
  congrArg Prod.snd (normalizedCore_read L BL C g hA hΓ hCov R0 R1 R2 Ra H HL s i x hx)

theorem conjugatedOrdinaryCore_read (w : BaseWeight A) (s : Src)
    (i : A.Chart) (x : A.Model) :
    targetRead R0 Ra H (Pw w s) i x = (w.val (A.projection i x))⁻¹ •
      targetRead R0 Ra H (P (coreEquiv R1.toNativeLinearTransport w s)) i x := by
  rw [conjugatedOrdinaryCore_global, targetRead_inverse_weight]

theorem conjugatedNormalizedCore_read (w : BaseWeight A) (s : Src)
    (i : A.Chart) (x : A.Model) :
    targetRead R0 Ra H (Nw w s) i x = (w.val (A.projection i x))⁻¹ •
      targetRead R0 Ra H (N (coreEquiv R1.toNativeLinearTransport w s)) i x := by
  rw [conjugatedNormalizedCore_global, targetRead_inverse_weight]

theorem conjugatedOrdinaryCore_scalar (w : BaseWeight A) (s : Src)
    (i : A.Chart) (x : A.Model) (hx : x ∈ A.domain i) :
    (Pw w s).1.val i x Fin.elim0 = (w.val (A.projection i x))⁻¹ •
      metricTrace g i x (orderedCovariantTensor C i
        ((coreEquiv R1.toNativeLinearTransport w s).val i) x) := by
  rw [conjugatedOrdinaryCore_global]
  change (w.val (A.projection i x))⁻¹ • (P (coreEquiv R1.toNativeLinearTransport w s)).1.val i x Fin.elim0 = _
  rw [ordinaryCore_scalar L BL C g hA hΓ hCov R0 R1 R2 Ra H HL _ i x hx]

theorem conjugatedOrdinaryCore_sd (w : BaseWeight A) (s : Src)
    (i : A.Chart) (x : A.Model) (hx : x ∈ A.domain i) :
    (Pw w s).2.val.val i x = (w.val (A.projection i x))⁻¹ • nativeSelfDualProjection A V H i x
      (realAlternationLinear A.dimension 2 (V i) (orderedCovariantTensor C i
        ((coreEquiv R1.toNativeLinearTransport w s).val i) x)) := by
  rw [conjugatedOrdinaryCore_global]
  change (w.val (A.projection i x))⁻¹ • (P (coreEquiv R1.toNativeLinearTransport w s)).2.val.val i x = _
  rw [ordinaryCore_sd L BL C g hA hΓ hCov R0 R1 R2 Ra H HL _ i x hx]

theorem conjugatedNormalizedCore_scalar (w : BaseWeight A) (s : Src)
    (i : A.Chart) (x : A.Model) (hx : x ∈ A.domain i) :
    (Nw w s).1.val i x Fin.elim0 = (w.val (A.projection i x))⁻¹ •
      (-metricTrace g i x (orderedCovariantTensor C i
        ((coreEquiv R1.toNativeLinearTransport w s).val i) x)) := by
  rw [conjugatedNormalizedCore_global]
  change (w.val (A.projection i x))⁻¹ • (N (coreEquiv R1.toNativeLinearTransport w s)).1.val i x Fin.elim0 = _
  rw [normalizedCore_scalar L BL C g hA hΓ hCov R0 R1 R2 Ra H HL _ i x hx]

theorem conjugatedNormalizedCore_sd (w : BaseWeight A) (s : Src)
    (i : A.Chart) (x : A.Model) (hx : x ∈ A.domain i) :
    (Nw w s).2.val.val i x = (w.val (A.projection i x))⁻¹ •
      (Real.sqrt 2 • nativeSelfDualProjection A V H i x
        (realAlternationLinear A.dimension 2 (V i) (orderedCovariantTensor C i
          ((coreEquiv R1.toNativeLinearTransport w s).val i) x))) := by
  rw [conjugatedNormalizedCore_global]
  change (w.val (A.projection i x))⁻¹ • (N (coreEquiv R1.toNativeLinearTransport w s)).2.val.val i x = _
  rw [normalizedCore_sd L BL C g hA hΓ hCov R0 R1 R2 Ra H HL _ i x hx]

theorem conjugatedOrdinaryCore_logCorrection (w : BaseWeight A) (s : Src)
    (i : A.Chart) (x : A.Model) (hx : x ∈ A.domain i) :
    targetRead R0 Ra H (Pw w s) i x = targetRead R0 Ra H (P s) i x +
      (metricTrace g i x (logCorrection C R1 w s i x),
        nativeSelfDualProjection A V H i x
          (realAlternationLinear A.dimension 2 (V i) (logCorrection C R1 w s i x))) := by
  change targetRead R0 Ra H (scalarFlip R0 Ra H (Qw w s)) i x = _
  rw [targetRead_scalarFlip,
    conjugatedGaugeCore_logCorrection L BL C g hA hΓ hCov R0 R1 R2 Ra H HL w s i x hx,
    ordinaryCore_read L BL C g hA hΓ hCov R0 R1 R2 Ra H HL s i x hx]
  apply Prod.ext
  · change -((chartGaugeCore g H C R1 s i x).1 +
        (gaugeTraceSD g H i x (logCorrection C R1 w s i x)).1) =
      -(chartGaugeCore g H C R1 s i x).1 + metricTrace g i x (logCorrection C R1 w s i x)
    rw [gaugeTraceSD_fst]
    exact ((neg_add_rev _ _).trans (add_comm _ _)).trans
      (congrArg (fun z => -(chartGaugeCore g H C R1 s i x).1 + z) (neg_neg _))
  · rfl

theorem conjugatedOrdinaryCore_deck (w : BaseWeight A) (s : Src)
    (i : A.Chart) (d : ZMod (A.order i)) (x : A.Model) (hx : x ∈ A.domain i) :
    ((Pw w s).1.val i (A.deck i d x) =
      R0.toNativeLinearTransport.deck i d x ((Pw w s).1.val i x)) ∧
    ((Pw w s).2.val.val i (A.deck i d x) =
      Ra.toNativeLinearTransport.deck i d x ((Pw w s).2.val.val i x)) :=
  ⟨(Pw w s).1.property.2.1.1 i d x hx, (Pw w s).2.val.property.2.1.1 i d x hx⟩

theorem conjugatedOrdinaryCore_overlap (w : BaseWeight A) (s : Src)
    (a : A.Arrow) (x : A.Model) (hx : x ∈ A.arrowDomain a) :
    ((Pw w s).1.val (A.targetChart a) (A.arrow a x) =
      R0.toNativeLinearTransport.overlap a x ((Pw w s).1.val (A.sourceChart a) x)) ∧
    ((Pw w s).2.val.val (A.targetChart a) (A.arrow a x) =
      Ra.toNativeLinearTransport.overlap a x ((Pw w s).2.val.val (A.sourceChart a) x)) :=
  ⟨(Pw w s).1.property.2.1.2 a x hx, (Pw w s).2.val.property.2.1.2 a x hx⟩

theorem conjugatedNormalizedCore_deck (w : BaseWeight A) (s : Src)
    (i : A.Chart) (d : ZMod (A.order i)) (x : A.Model) (hx : x ∈ A.domain i) :
    ((Nw w s).1.val i (A.deck i d x) =
      R0.toNativeLinearTransport.deck i d x ((Nw w s).1.val i x)) ∧
    ((Nw w s).2.val.val i (A.deck i d x) =
      Ra.toNativeLinearTransport.deck i d x ((Nw w s).2.val.val i x)) :=
  ⟨(Nw w s).1.property.2.1.1 i d x hx, (Nw w s).2.val.property.2.1.1 i d x hx⟩

theorem conjugatedNormalizedCore_overlap (w : BaseWeight A) (s : Src)
    (a : A.Arrow) (x : A.Model) (hx : x ∈ A.arrowDomain a) :
    ((Nw w s).1.val (A.targetChart a) (A.arrow a x) =
      R0.toNativeLinearTransport.overlap a x ((Nw w s).1.val (A.sourceChart a) x)) ∧
    ((Nw w s).2.val.val (A.targetChart a) (A.arrow a x) =
      Ra.toNativeLinearTransport.overlap a x ((Nw w s).2.val.val (A.sourceChart a) x)) :=
  ⟨(Nw w s).1.property.2.1.2 a x hx, (Nw w s).2.val.property.2.1.2 a x hx⟩

theorem conjugatedNormalizedCore_selfDual (w : BaseWeight A) (s : Src)
    (i : A.Chart) (x : A.Model) (hx : x ∈ A.domain i) :
    H.star i x ((Nw w s).2.val.val i x) = (Nw w s).2.val.val i x :=
  (Nw w s).2.property i x hx

#print axioms ordinaryCore
#print axioms normalizedCore
#print axioms conjugatedOrdinaryCore_global
#print axioms conjugatedNormalizedCore_global
#print axioms conjugatedOrdinaryCore_logCorrection
#print axioms conjugatedNormalizedCore_overlap

end I13OriginalNormalizedConjugation
end KnotHolonomy.ContractRevision20261117.SourceForward0306
