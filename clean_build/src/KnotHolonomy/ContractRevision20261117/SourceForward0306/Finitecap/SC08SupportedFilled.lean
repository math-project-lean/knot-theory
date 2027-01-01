import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC01ActualCompactQuotient
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC08ActualRelativePrimitives
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
open Set Function Manifold Topology
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC08
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceActualCapInteriorModel SourceCapFilledSmoothManifold
open SC01 SC03 SC07 GC01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "Fc" => CapFilledCarrier x d n
local notation "Bc" => actualBoundary x d n hn
local notation "Oc" => capInteriorOpen x d n hn
local notation "IF" => 𝓡∂ 4
local notation "IM" => 𝓘(ℝ,E4)

/-- Vanishing off one compact subset lying strictly in the original M. -/
def supportedInside (k : ℕ) (a : OmegaF x d n hn k) : Prop :=
  ∃ A : Set Fc, IsCompact A ∧ A ⊆ (Oc : Set Fc) ∧ ∀ p ∉ A, a.val p = 0

def filledCompact (k : ℕ) : Submodule ℂ (OmegaF x d n hn k) where
  carrier := {a | supportedInside x d n hn k a}
  zero_mem' := ⟨∅,isCompact_empty,empty_subset _,fun _ _ => rfl⟩
  add_mem' := by
    rintro a b ⟨A,hA,hAM,ha⟩ ⟨B,hB,hBM,hb⟩
    refine ⟨A ∪ B,hA.union hB,union_subset hAM hBM,?_⟩
    intro p hp
    change a.val p + b.val p = 0
    rw [ha p (fun h => hp (Or.inl h)), hb p (fun h => hp (Or.inr h)),zero_add]
  smul_mem' := by
    rintro c a ⟨A,hA,hAM,ha⟩
    refine ⟨A,hA,hAM,?_⟩
    intro p hp
    change c • a.val p = 0
    rw [ha p hp]
    apply ContinuousAlternatingMap.ext
    intro v
    exact mul_zero c

theorem supportedTraceZero (k : ℕ) (a : OmegaF x d n hn k)
    (ha : supportedInside x d n hn k a) : tangentialTrace x d n hn k a = 0 := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI := actualBoundaryChartedSpace x d n hn
  letI := actualBoundary_smoothAtlas x d n hn
  obtain ⟨A,_,hAM,hz⟩ := ha
  apply Subtype.ext
  funext b
  let L : (Fin 3 → ℝ) →L[ℝ] E4 :=
    mfderiv 𝓘(ℝ,Fin 3 → ℝ) IF (Subtype.val : Boundary x d n hn → Fc) b
  have he := congrArg (fun W : E4 [⋀^Fin k]→L[ℝ] ℂ => W.compContinuousLinearMap L)
    (hz b.val (fun hp => b.property (hAM hp)))
  exact he.trans (by apply ContinuousAlternatingMap.ext; intro v; rfl)

theorem restrict_supported_compact (k : ℕ) (a : OmegaF x d n hn k)
    (ha : supportedInside x d n hn k a) :
    filledInteriorRestriction x d n hn k a ∈ OmegaC x d n hn k := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI := capInteriorEuclideanChartedSpace x d n hn
  letI := capInteriorEuclideanIsManifold x d n hn
  letI := SourceCapFilledHausdorff.capFilled_t2Space x d n
  obtain ⟨A,hA,hAM,hzero⟩ := ha
  let l : ↥Oc → Fc := Subtype.val
  have hpre : IsCompact (l ⁻¹' A) :=
    (IsEmbedding.subtypeVal.isCompact_iff).mpr (by rwa [image_preimage_eq_inter_range, inter_eq_left.mpr
      (show A ⊆ range l from fun p hp => ⟨⟨p,hAM hp⟩,rfl⟩)])
  change IsCompact (retainedSupport x d n hn k (filledInteriorRestriction x d n hn k a))
  apply hpre.of_isClosed_subset isClosed_closure
  apply closure_minimal _ (hA.isClosed.preimage continuous_subtype_val)
  intro p hp
  by_contra hnA
  apply hp
  let L : E4 →L[ℝ] E4 := mfderiv IM IF l p
  have he := congrArg (fun W : E4 [⋀^Fin k]→L[ℝ] ℂ => W.compContinuousLinearMap L)
    (hzero p.val hnA)
  exact he.trans (by apply ContinuousAlternatingMap.ext; intro v; rfl)

def restrictSupported (k : ℕ) :
    filledCompact x d n hn k →ₗ[ℂ] OmegaC x d n hn k :=
  ((filledInteriorRestriction x d n hn k).comp (filledCompact x d n hn k).subtype).codRestrict
    (OmegaC x d n hn k) (fun a => restrict_supported_compact x d n hn k a.val a.property)

def supportedToRelative (k : ℕ) :
    filledCompact x d n hn k →ₗ[ℂ] Erel x d n hn k :=
  (filledCompact x d n hn k).subtype.codRestrict (Erel x d n hn k)
    (fun a => supportedTraceZero x d n hn k a.val a.property)

#print axioms restrictSupported
#print axioms supportedToRelative
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC08
