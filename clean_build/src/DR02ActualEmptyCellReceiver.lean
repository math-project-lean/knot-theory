import DR02RelativeWeightDefect

universe uRaw36

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
open Set Function Manifold Topology
open scoped ContDiff Manifold Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DR02ActualEmptyCellReceiver
open SC01 DR01 GC01
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open DR02OriginalRelativeZeroActualConsumer DR02RelativeWeightedOpenExtension
open DR02RelativeWeightRestriction DR02RelativeWeightDefect

private theorem pullback_identity {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]
    {f : M → M} (hf : ContMDiff I I ∞ f) (he : f = id) (q : ℕ) :
    nativeSmoothPullback I I hf q = LinearMap.id := by
  subst f
  ext a : 1
  apply Subtype.ext
  funext p
  ext v
  change a.val p (fun i => mfderiv I I id p (v i)) = a.val p v
  rw [mfderiv_id]
  rfl

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
variable (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local notation "F" => SC01.Filled x d n
local notation "B" => actualBoundary x d n hn
local notation "IF" => 𝓡∂ 4
local notation "IB" => 𝓘(ℝ, Fin 3 → ℝ)
local notation "P" => (rawSelected x d n hn raw)
private abbrev emptyCell := W x d n hn raw (∅ : Finset ↥((P).partition.labels))
local notation "U₀" => (emptyCell x d n hn raw)
attribute [local irreducible] rawSelected

theorem emptyCell_top : U₀ = ⊤ := by
  ext p
  simp [W]

private theorem mem_emptyCell (p : F) : p ∈ U₀ := by
  rw [emptyCell_top x d n hn raw]
  trivial

def filledSection : F → U₀ := fun p => ⟨p,mem_emptyCell x d n hn raw p⟩

def boundarySection : B → actualOpenBoundary x d n hn U₀ :=
  fun b => ⟨b,mem_emptyCell x d n hn raw b.val⟩

private theorem filledSection_smooth :
    letI := capFilledChartedSpace x d n hn
    ContMDiff IF IF ∞ (filledSection x d n hn raw) := by
  letI := capFilledChartedSpace x d n hn
  exact (ContMDiff.subtypeVal_comp_iff U₀ (filledSection x d n hn raw)).mp contMDiff_id

private theorem boundarySection_smooth :
    letI := actualBoundaryChartedSpace x d n hn
    ContMDiff IB IB ∞ (boundarySection x d n hn raw) := by
  letI := actualBoundaryChartedSpace x d n hn
  exact (ContMDiff.subtypeVal_comp_iff (actualOpenBoundary x d n hn U₀)
    (boundarySection x d n hn raw)).mp contMDiff_id

def returnFilled (q : ℕ) : localForms x d n hn U₀ q →ₗ[ℂ] OmegaF x d n hn q := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  exact nativeSmoothPullback IF IF (filledSection_smooth x d n hn raw) q

def returnBoundary (q : ℕ) : localBoundaryForms x d n hn U₀ q →ₗ[ℂ] OmegaB x d n hn q := by
  letI := actualBoundaryChartedSpace x d n hn
  letI := actualBoundary_smoothAtlas x d n hn
  exact nativeSmoothPullback IB IB (boundarySection_smooth x d n hn raw) q

/-- The original SC01 boundary inclusion is the same on both routes. -/
theorem returnFilled_trace (q : ℕ) :
    (tangentialTrace x d n hn q).comp (returnFilled x d n hn raw q) =
      (returnBoundary x d n hn raw q).comp (localTrace x d n hn U₀ q) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI := actualBoundaryChartedSpace x d n hn
  letI := actualBoundary_smoothAtlas x d n hn
  simp only [tangentialTrace,returnFilled,returnBoundary,localTrace,nativeSmoothPullback_comp]

def fromEmpty (q : ℕ) : localRelative x d n hn U₀ q →ₗ[ℂ] Erel x d n hn q :=
  ((returnFilled x d n hn raw q).comp (localRelative x d n hn U₀ q).subtype).codRestrict _ (by
    intro a
    have hh := LinearMap.congr_fun (returnFilled_trace x d n hn raw q) a.val
    change tangentialTrace x d n hn q (returnFilled x d n hn raw q a.val) = 0
    rw [show tangentialTrace x d n hn q (returnFilled x d n hn raw q a.val) =
      returnBoundary x d n hn raw q (localTrace x d n hn U₀ q a.val) from hh,
      show localTrace x d n hn U₀ q a.val = 0 from a.property,map_zero])

abbrev toEmpty (q : ℕ) := restrictRelative x d n hn U₀ q

theorem fromEmpty_toEmpty (q : ℕ) (a : Erel x d n hn q) :
    fromEmpty x d n hn raw q (toEmpty x d n hn raw q a) = a := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  apply Subtype.ext
  change ((returnFilled x d n hn raw q).comp (restrictFilled x d n hn U₀ q)) a.val = a.val
  simp only [returnFilled,restrictFilled,nativeSmoothPullback_comp]
  rw [pullback_identity IF _ (by funext p; rfl),LinearMap.id_apply]

theorem toEmpty_fromEmpty (q : ℕ) (a : localRelative x d n hn U₀ q) :
    toEmpty x d n hn raw q (fromEmpty x d n hn raw q a) = a := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  apply Subtype.ext
  change ((restrictFilled x d n hn U₀ q).comp (returnFilled x d n hn raw q)) a.val = a.val
  simp only [returnFilled,restrictFilled,nativeSmoothPullback_comp]
  rw [pullback_identity IF _ (by funext p; apply Subtype.ext; rfl),LinearMap.id_apply]

def emptyCellEquiv (q : ℕ) : Erel x d n hn q ≃ₗ[ℂ] localRelative x d n hn U₀ q :=
  { toEmpty x d n hn raw q with
    invFun := fromEmpty x d n hn raw q
    left_inv := fromEmpty_toEmpty x d n hn raw q
    right_inv := toEmpty_fromEmpty x d n hn raw q }

theorem toEmpty_chain (q : ℕ) :
    (localRelativeD x d n hn U₀ q).comp (toEmpty x d n hn raw q) =
      (toEmpty x d n hn raw (q+1)).comp (dRel x d n hn q) :=
  restrictRelative_chain x d n hn U₀ q

theorem fromEmpty_chain (q : ℕ) (a : localRelative x d n hn U₀ q) :
    fromEmpty x d n hn raw (q+1) (localRelativeD x d n hn U₀ q a) =
      dRel x d n hn q (fromEmpty x d n hn raw q a) := by
  apply (emptyCellEquiv x d n hn raw (q+1)).injective
  change toEmpty x d n hn raw (q+1) _ = toEmpty x d n hn raw (q+1) _
  rw [toEmpty_fromEmpty]
  have hh := LinearMap.congr_fun (toEmpty_chain x d n hn raw q) (fromEmpty x d n hn raw q a)
  change localRelativeD x d n hn U₀ q (toEmpty x d n hn raw q (fromEmpty x d n hn raw q a)) = _ at hh
  rw [toEmpty_fromEmpty] at hh
  exact hh

private theorem toEmpty_le (s : Finset ↥((P).partition.labels)) : W x d n hn raw s ≤ U₀ :=
  fun p _ => mem_emptyCell x d n hn raw p

private theorem intoEmpty_smooth (s : Finset ↥((P).partition.labels)) :
    letI := capFilledChartedSpace x d n hn
    ContMDiff IF IF ∞ (fun p : W x d n hn raw s =>
      (⟨p.val,toEmpty_le x d n hn raw s p.property⟩ : U₀)) := by
  letI := capFilledChartedSpace x d n hn
  apply (ContMDiff.subtypeVal_comp_iff U₀ _).mp
  exact contMDiff_subtype_val

/-- Restricting the empty cell along its existing literal inclusion is
the original SC01 restriction directly to that same W_s. -/
theorem restrict_via_empty (s : Finset ↥((P).partition.labels)) (q : ℕ) (a : Erel x d n hn q) :
    relPull x d n hn (toEmpty_le x d n hn raw s) q (toEmpty x d n hn raw q a) =
      restrictRelative x d n hn (W x d n hn raw s) q a := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  apply Subtype.ext
  rw [relPull_val]
  change ((nativeSmoothPullback IF IF (intoEmpty_smooth x d n hn raw s) q).comp (restrictFilled x d n hn U₀ q)) a.val =
    restrictFilled x d n hn (W x d n hn raw s) q a.val
  simp only [restrictFilled,nativeSmoothPullback_comp]

#print axioms emptyCell_top
#print axioms returnFilled_trace
#print axioms emptyCellEquiv
#print axioms toEmpty_chain
#print axioms fromEmpty_chain
#print axioms restrict_via_empty
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DR02ActualEmptyCellReceiver
