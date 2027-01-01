import DR02SC14OrdinarySupplierCurrent
import DR02ActualAugmentationReceiver
import DR02ActualGradingAndDefect

universe uRaw36

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 450000
open Set Function Filter Finset Manifold Topology
open scoped BigOperators ContDiff Manifold Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SC01 DR01 GC01 SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open DR02OriginalRelativeZeroActualConsumer DR02RelativeWeightedOpenExtension
open DR02RelativeWeightRestriction DR02RelativeWeightDefect
open DR02ActualRelativeHorizontal DR02ActualRelativeSignedSquares
open DR02ActualProductNilpotence DR02ActualFiniteContraction DR02ActualEmptyCellReceiver
open DR02ActualOrdinaryHorizontal DR02ActualAugmentationReceiver DR02ActualGradingAndDefect

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
variable (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local notation "RawCover" => (rawSelected x d n hn raw)
local notation "IF" => 𝓡∂ 4
local notation "ιF" => inclusion (actualBoundary x d n hn) true
local notation "AugProd" => All x d n hn raw
local notation "G" => Global x d n hn
local notation "T" => Pos x d n hn raw
local notation "δh" => (dHorz x d n hn raw)
local notation "A₀" => (A x d n hn raw)
local notation "B₀" => (B x d n hn raw)
local notation "D₀" => (D x d n hn raw)
local notation "J₀" => (J x d n hn raw)
local notation "b₀" => (b x d n hn raw)
local notation "e₀" => (e x d n hn raw)
local notation "j₀" => (j x d n hn raw)
local notation "r₀" => (r x d n hn raw)
local notation "gD₀" => (gD x d n hn)
local notation "DT₀" => (DT x d n hn raw)
local notation "i₀" => (i x d n hn raw)
local notation "P₀" => (DR02ActualAugmentationReceiver.P x d n hn raw)
local notation "h₀" => (h x d n hn raw)

attribute [local irreducible] rawSelected
attribute [local instance] Classical.propDecidable
local instance : LinearOrder ↥((rawSelected x d n hn raw).partition.labels) := slotOrder x d n hn raw
@[instance_reducible] local instance : DecidableEq ↥((rawSelected x d n hn raw).partition.labels) :=
  letI : DecidableEq (Double (actualBoundary x d n hn)) := Classical.decEq _
  fun a b => a.instDecidableEq b

@[instance_reducible] private def subAG {U : Type*} [AddCommGroup U] [Module ℂ U]
    (S : Submodule ℂ U) : AddCommGroup S := inferInstance
@[instance_reducible] private def piAG {I : Type*} {C : I → Type*}
    [∀ i, AddCommGroup (C i)] : AddCommGroup (∀ i, C i) := inferInstance
@[instance_reducible] private def cellAG (q : ℕ) (s : Finset ↥((rawSelected x d n hn raw).partition.labels)) :
    AddCommGroup ↥(localRelative x d n hn (W x d n hn raw s) q) := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  let U := W x d n hn raw s
  letI : AddCommGroup ↥(localForms x d n hn U q) := subAG (NativeSmooth (M := U) (𝓡∂ 4) q)
  exact subAG (localRelative x d n hn U q)
@[instance_reducible] local instance : AddCommGroup (All x d n hn raw) :=
  @piAG ℕ _ (fun q => @piAG _ _ (fun s => cellAG x d n hn raw q s))
@[instance_reducible] private def globalAG (q : ℕ) : AddCommGroup ↥(Erel x d n hn q) := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  letI : AddCommGroup ↥(OmegaF x d n hn q) :=
    subAG (NativeSmooth (M := SC01.Filled x d n) (𝓡∂ 4) q)
  exact subAG (Erel x d n hn q)
@[instance_reducible] local instance : AddCommGroup G :=
  @piAG ℕ _ (fun q => globalAG x d n hn q)
@[instance_reducible] private def agToGroup {A : Type*} (g : AddCommGroup A) : AddGroup A := by
  letI := g
  infer_instance
@[instance_reducible] local instance : AddGroup AugProd :=
  agToGroup (@piAG ℕ _ (fun q => @piAG _ _ (fun s => cellAG x d n hn raw q s)))
@[instance_reducible] local instance : AddGroup G :=
  agToGroup (@piAG ℕ _ (fun q => globalAG x d n hn q))
@[instance_reducible] local instance : AddCommGroup ↥(Pos x d n hn raw) :=
  subAG (LinearMap.ker (b x d n hn raw))

/-- Both rows use the same Raw pullback cells, weights, and ordered incidences. -/
structure DR02PartitionRow : Prop where
  ordinary : ∀ q : ℕ,
    (absDelta x d n hn raw q).comp (absH x d n hn raw q) +
      (absH x d n hn raw q).comp (absDelta x d n hn raw q) = LinearMap.id
  relative : ∀ q : ℕ,
    (delta x d n hn raw q).comp (H x d n hn raw q) +
      (H x d n hn raw q).comp (delta x d n hn raw q) = LinearMap.id
  delta_include : ∀ q : ℕ,
    (kernelInclude x d n hn raw q).comp (delta x d n hn raw q) =
      (absDelta x d n hn raw q).comp (kernelInclude x d n hn raw q)
  H_include : ∀ q : ℕ,
    (kernelInclude x d n hn raw q).comp (H x d n hn raw q) =
      (absH x d n hn raw q).comp (kernelInclude x d n hn raw q)

/-- The maps here are the original signed maps, not fields that may choose alternatives. -/
structure DR02SignedAugmentation : Prop where
  finite_inverse : A₀ * B₀ = 1 ∧ B₀ * A₀ = 1
  intertwine : D₀ * A₀ = A₀ * δh
  total_square : D₀ ^ 2 = 0
  finite_homotopy : D₀ * J₀ + J₀ * D₀ = 1
  raises : ∀ {t : ℕ} {a : AugProd}, Pure x d n hn raw t a → Pure x d n hn raw (t+1) (D₀ a)
  lowers : ∀ {t : ℕ} {a : AugProd}, Pure x d n hn raw (t+1) a → Pure x d n hn raw t (J₀ a)
  annihilates_zero_grade : ∀ {a : AugProd}, Pure x d n hn raw 0 a → J₀ a = 0
  empty_retract : ∀ a : G, b₀ (e₀ a) = a
  empty_chain_signed : ∀ a : AugProd, b₀ (D₀ a) = -gD₀ (b₀ a)
  positive_retract : ∀ a : T, r₀ (j₀ a) = a
  augmented_split : ∀ a : AugProd, j₀ (r₀ a) + e₀ (b₀ a) = a
  positive_chain : ∀ a : T, D₀ (j₀ a) = j₀ (DT₀ a)
  global_chain_signed : ∀ a : G, D₀ (e₀ a) = -e₀ (gD₀ a) + j₀ (i₀ a)
  retraction : ∀ a : G, P₀ (i₀ a) = a
  retraction_chain : ∀ a : T, gD₀ (P₀ a) = P₀ (DT₀ a)
  inclusion_chain : ∀ a : G, DT₀ (i₀ a) = i₀ (gD₀ a)
  positive_square : ∀ a : T, DT₀ (DT₀ a) = 0
  positive_homotopy : ∀ a : T, i₀ (P₀ a) + DT₀ (h₀ a) + h₀ (DT₀ a) = a
  singleton : ∀ (a : G) (q : ℕ) (l : ↥((rawSelected x d n hn raw).partition.labels)),
    (i₀ a).val q {l} = restrictRelative x d n hn (W x d n hn raw {l}) q (a q)
  zero_elsewhere : ∀ (a : G) (q : ℕ) (s : Finset ↥((rawSelected x d n hn raw).partition.labels)),
    s.card ≠ 1 → (i₀ a).val q s = 0

/-- The very same weighted term appears in the signed sum, chart, and support equations. -/
structure DR02WeightTerms : Prop where
  signed_sum : ∀ (q : ℕ) (a : Family x d n hn raw q) (s : Finset ↥((rawSelected x d n hn raw).partition.labels)),
    V x d n hn raw q (H x d n hn raw q a) s +
      H x d n hn raw (q+1) (V x d n hn raw q a) s =
    verticalSign s.card • (∑ l : ↥((rawSelected x d n hn raw).partition.labels), if l ∈ s then 0 else
      (slotSign s l : ℂ) • actualDefect x d n hn raw l s q (a (insert l s)))
  inside_chart : ∀ (l : ↥((rawSelected x d n hn raw).partition.labels)) (s : Finset ↥((rawSelected x d n hn raw).partition.labels))
    (q : ℕ) (a : localRelative x d n hn (W x d n hn raw (insert l s)) q)
    (p : W x d n hn raw (insert l s)) (z : E4),
    (letI := capFilledChartedSpace x d n hn; z ∈ (extChartAt IF p).target) →
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    let e := extChartAt IF p
    let f := fun v => (RawCover).partition.weight l.val (ιF (e.symm v).val)
    let form := nativeCoordinate IF q a.val.val p
    nativeCoordinate IF (q+1)
        (relPull x d n hn (actual_W_anti x d n hn raw (Finset.subset_insert l s)) (q+1)
          (actualDefect x d n hn raw l s q a)).val.val p z =
      ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E4 ℂ
        ((fderivWithin ℝ f e.target z).smulRight (form z))
  outside : ∀ (l : ↥((rawSelected x d n hn raw).partition.labels)) (s : Finset ↥((rawSelected x d n hn raw).partition.labels))
    (q : ℕ) (a : localRelative x d n hn (W x d n hn raw (insert l s)) q)
    (y : W x d n hn raw s),
    y ∉ tsupport (fun v : W x d n hn raw s => (RawCover).partition.weight l.val (ιF v.val)) →
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    let b := (actualDefect x d n hn raw l s q a).val
    b.val y = (0 : TangentSpace IF y [⋀^Fin (q+1)]→L[ℝ] ℂ)

/-- C0306-266: exactly the three material fields fixed by the DR02 row. -/
structure DR02Data where
  partitionRow : DR02PartitionRow x d n hn raw
  signedAugmentation : DR02SignedAugmentation x d n hn raw
  weightTerms : DR02WeightTerms x d n hn raw

/-- The original Raw witness supplies every map; no DR02 hypothesis is required. -/
theorem actualDR02Data : DR02Data x d n hn raw := {
  partitionRow :=
    { ordinary := DR02SC14OrdinarySupplierCurrent.ordinary_row_from_SC14_requalified x d n hn raw
      relative := actual_horizontal_anticommutator x d n hn raw
      delta_include := kernel_delta x d n hn raw
      H_include := kernel_H x d n hn raw }
  signedAugmentation :=
    { finite_inverse := actual_finite_inverse_pair x d n hn raw
      intertwine := actual_intertwine_forward x d n hn raw
      total_square := actual_total_square x d n hn raw
      finite_homotopy := actual_finite_contraction_identity x d n hn raw
      raises := fun ha => actual_D_raises_Pure x d n hn raw ha
      lowers := fun ha => actual_J_lowers_Pure x d n hn raw ha
      annihilates_zero_grade := fun ha => actual_J_annihilates_Pure_zero x d n hn raw ha
      empty_retract := b_e x d n hn raw
      empty_chain_signed := b_D x d n hn raw
      positive_retract := r_j x d n hn raw
      augmented_split := j_r_split x d n hn raw
      positive_chain := D_j x d n hn raw
      global_chain_signed := D_e x d n hn raw
      retraction := P_i x d n hn raw
      retraction_chain := P_chain x d n hn raw
      inclusion_chain := i_chain x d n hn raw
      positive_square := DT_square x d n hn raw
      positive_homotopy := positive_homotopy x d n hn raw
      singleton := i_singleton x d n hn raw
      zero_elsewhere := i_card_ne_one x d n hn raw }
  weightTerms :=
    { signed_sum := actual_signed_H_defect x d n hn raw
      inside_chart := actualDefect_inside_chart x d n hn raw
      outside := actualDefect_outside x d n hn raw }
  }

#print axioms actualDR02Data

end KnotHolonomy.ContractRevision20261117.SourceForward0306
