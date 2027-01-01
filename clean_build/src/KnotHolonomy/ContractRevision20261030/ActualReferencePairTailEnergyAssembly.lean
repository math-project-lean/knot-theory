import KnotHolonomy.ContractRevision20261030.ActualAnchoredBaselinePatchEnergy
import KnotHolonomy.ContractRevision20261030.ActualNormalPacketPhysicalEnergy
import KnotHolonomy.ContractRevision20261030.ActualReferencePairGlobalEnergyAssembly

/-!
SOURCE_ONLY until exact complete native validation.

Only the actual ordinary packet estimates remain inputs to this assembly
consumer. The actual normal packet, original finite baseline cover, literal
end translation, and original source density are reused. The ordinary
supplier is allowed to choose a different finite constant for each fixed
derivative order; the finite sum is performed before any data argument.

No nonemptiness assumption on an end is added. An anchor is chosen once
when its actual source is nonempty; otherwise that physical end is empty
and its restricted integral is zero. There is no constant uniform over
all fallback anchors, no replacement for the original N(x), and no new
final Input. The actual ordinary supplier and native gates remain OPEN.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261030.ActualReferencePairTailEnergyAssembly
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020
open PositiveWeightSupply NativeTimeSlabCover NativeEndReferenceCalculus
open NativeEndPhysicalInverse NativeEndTranslationSlabs NativeOriginalComplementAnchor
open KnotHolonomy.ContractRevision20261021.CovariantSobolev
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261021.FaithfulCompletion
open KnotHolonomy.ContractRevision20261021.ActualRawMetricAdmission
open KnotHolonomy.ContractRevision20261030
open ActualRegularBackgroundDifference ActualOriginalLowerClosure ActualReferencePairClosure
open ActualGenuineTargetRangeApproximation ActualReferencePairHighEnergy
open ActualBaselineFixedLocalPatches ActualAnchoredBaselinePatchEnergy
open ActualNormalPacketPhysicalEnergy ActualReferencePairGlobalEnergyAssembly

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

/-- Packaging of the unchanged intermediate objects, not a replacement
for the final Input or an assumption of a high-norm lift. -/
structure ActualSmoothGenuinePairDatum
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S) where
  pair : actualReferencePairSpace S D0
  target : actualGraphTarget S
  genuine : target ∈ actualGenuineHighTargetCore S
  output : actualReferencePairOutput S D0 pair = actualHighToBaseTarget S target
  tensor : CovariantTensor S.bundle 1
  smooth : SmoothTensor AdjointModel tensor
  orbifold : OrbifoldSmoothTensor S.bundle S.atlas 1 tensor
  physical : PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference.val.val S.nativeAdjoint 1 0 (fun _ => 1)
    (actualReferencePairValue S D0 pair) tensor

private theorem jetSquare_measurable
    (T : CovariantTensor S.bundle 1) (hT : SmoothTensor AdjointModel T) (j : ℕ) :
    Measurable (fun q =>
      ‖weightedJet AdjointModel S.metricData.metric S.nativeAdjoint.val coefficientBasis
        (fun _ => 1) T j q‖ₑ^(2 : ℕ)) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  simpa only [Function.comp_apply,ofReal_norm] using
    (ENNReal.measurable_ofReal.comp
      (rawAdjoint_unweightedJet_measurable S 1 T hT j).norm).pow_const (2 : ℕ)

private theorem endSlab_bound_from_fixed_anchor {A : Type*}
    (side : Bool) (f e : A → ASDGeometry.Complement S.completion → ℝ≥0∞)
    (hanchor : ∀ anchor : endSource (G := S.completion) side,
      ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (n : ℕ) (hn : 2 ≤ n) (a : A),
        (∫⁻ q in {q : ASDGeometry.Complement S.completion |
          q.val ∈ actualEndOpen S.completion side ∧ q ∈ actualTimeSlab S.completion n},
          f a q ∂S.measure) ≤
        C*∫⁻ q in actualExpandedTimeSlab S.completion n, e a q ∂S.measure) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (n : ℕ) (hn : 2 ≤ n) (a : A),
      (∫⁻ q in {q : ASDGeometry.Complement S.completion |
        q.val ∈ actualEndOpen S.completion side ∧ q ∈ actualTimeSlab S.completion n},
        f a q ∂S.measure) ≤
      C*∫⁻ q in actualExpandedTimeSlab S.completion n, e a q ∂S.measure := by
  classical
  by_cases hn : Nonempty (endSource (G := S.completion) side)
  · exact hanchor (Classical.choice hn)
  · refine ⟨0,by simp,?_⟩
    intro n _ a
    have he : {q : ASDGeometry.Complement S.completion |
        q.val ∈ actualEndOpen S.completion side ∧ q ∈ actualTimeSlab S.completion n} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro q hq
      obtain ⟨p,hp⟩ := hq.1
      apply hn
      refine ⟨⟨p,?_⟩⟩
      change ASDGeometry.openEndMap (d := d) side p ∉ Set.range (Completion.surfaceMap d)
      rw [hp]
      exact q.property
    simp only [he,Measure.restrict_empty,lintegral_zero_measure,zero_mul,le_refl]

variable {delta : Bool → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas (fun _ => True) delta S.weight)

include hS hphi in
/-- The real normal packet and the original fixed baseline cover close
both end estimates once the actual ordinary packet bounds are supplied.
Only finitely many derivative-order constants are combined. -/
theorem actualReferencePair_two_end_energy_of_ordinary_patches
    (ell : ℕ) (hell : ell ≤ S.order-1)
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (hD0 : actualGraphRealizes S (fun _ => 0) D0)
    (hordinary : ∀ (side : Bool) (anchor : endSource (G := S.completion) side)
      (p : ActualOrdinaryBaselinePatch S hphi side ell) (j : ℕ) (hj : j ≤ ell+1),
      ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (n : ℕ) (hn : 2 ≤ n)
        (x : actualReferencePairSpace S D0) (y : actualGraphTarget S),
        y ∈ actualGenuineHighTargetCore S →
        actualReferencePairOutput S D0 x = actualHighToBaseTarget S y →
        ∀ (T : CovariantTensor S.bundle 1) (hT : SmoothTensor AdjointModel T)
          (hOrb : OrbifoldSmoothTensor S.bundle S.atlas 1 T),
          PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
            S.reference.val.val S.nativeAdjoint 1 0 (fun _ => 1) (actualReferencePairValue S D0 x) T →
          (∫⁻ q in nativePhysicalEndTranslation S.completion side anchor ((n : ℝ)-2)
            (nativeTailTranslationAmount_nonneg n hn) ''
            ((Subtype.val : ASDGeometry.Complement S.completion → Completion.Ambient d) ⁻¹' p.ambient),
            ‖weightedJet AdjointModel S.metricData.metric S.nativeAdjoint.val coefficientBasis
              (fun _ => 1) T j q‖ₑ^(2 : ℕ) ∂S.measure) ≤
            C*∫⁻ q in actualExpandedTimeSlab S.completion n,
              actualReferencePairHighEnergyDensity S ell hell D0 x y q ∂S.measure) :
    ∃ Ce : Bool → ℝ≥0∞, (∀ side, Ce side < ⊤) ∧
      ∀ (side : Bool) (n : ℕ) (hn : 2 ≤ n)
        (x : actualReferencePairSpace S D0) (y : actualGraphTarget S),
        y ∈ actualGenuineHighTargetCore S →
        actualReferencePairOutput S D0 x = actualHighToBaseTarget S y →
        ∀ (T : CovariantTensor S.bundle 1) (hT : SmoothTensor AdjointModel T)
          (hOrb : OrbifoldSmoothTensor S.bundle S.atlas 1 T),
          PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
            S.reference.val.val S.nativeAdjoint 1 0 (fun _ => 1) (actualReferencePairValue S D0 x) T →
          (∫⁻ q in {q : ASDGeometry.Complement S.completion |
            q.val ∈ actualEndOpen S.completion side ∧ q ∈ actualTimeSlab S.completion n},
            ∑ j : Fin (ell+2),
              ‖weightedJet AdjointModel S.metricData.metric S.nativeAdjoint.val coefficientBasis
                (fun _ => 1) T j.val q‖ₑ^(2 : ℕ) ∂S.measure) ≤
            Ce side*∫⁻ q in actualExpandedTimeSlab S.completion n,
              actualReferencePairHighEnergyDensity S ell hell D0 x y q ∂S.measure := by
  classical
  let A := ActualSmoothGenuinePairDatum S D0
  let f : A → ASDGeometry.Complement S.completion → ℝ≥0∞ := fun a q =>
    ∑ j : Fin (ell+2),
      ‖weightedJet AdjointModel S.metricData.metric S.nativeAdjoint.val coefficientBasis
        (fun _ => 1) a.tensor j.val q‖ₑ^(2 : ℕ)
  let e : A → ASDGeometry.Complement S.completion → ℝ≥0∞ := fun a =>
    actualReferencePairHighEnergyDensity S ell hell D0 a.pair a.target
  have hside (side : Bool) : ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ (n : ℕ) (hn : 2 ≤ n) (a : A),
        (∫⁻ q in {q : ASDGeometry.Complement S.completion |
          q.val ∈ actualEndOpen S.completion side ∧ q ∈ actualTimeSlab S.completion n},
          f a q ∂S.measure) ≤
        C*∫⁻ q in actualExpandedTimeSlab S.completion n, e a q ∂S.measure := by
    apply endSlab_bound_from_fixed_anchor S side f e
    intro anchor
    apply actualBaselinePatch_fixed_anchor_end_slab_energy S hS hphi side anchor ell f e
    intro p
    cases p with
    | inl p =>
      obtain ⟨C,hC,hbound⟩ := actualNormalPacket_expanded_slab_energy
        S hS hphi side anchor (nativeOriginalComplementAnchor S.completion) ell hell p
      refine ⟨C,hC,?_⟩
      intro n hn a
      exact hbound n hn D0 hD0 a.pair a.target a.output a.tensor a.smooth a.physical
    | inr p =>
      choose C hC hbound using fun j : Fin (ell+2) =>
        hordinary side anchor p j.val (by omega)
      refine ⟨∑ j : Fin (ell+2), C j,
        ENNReal.sum_lt_top.mpr (fun j _ => hC j),?_⟩
      intro n hn a
      change (∫⁻ q in _, ∑ j : Fin (ell+2),
        ‖weightedJet AdjointModel S.metricData.metric S.nativeAdjoint.val coefficientBasis
          (fun _ => 1) a.tensor j.val q‖ₑ^(2 : ℕ) ∂S.measure) ≤ _
      rw [lintegral_finsetSum' Finset.univ
        (fun j _ => (jetSquare_measurable S a.tensor a.smooth j.val).aemeasurable)]
      calc
        _ ≤ ∑ j : Fin (ell+2), C j*(∫⁻ q in actualExpandedTimeSlab S.completion n,
            e a q ∂S.measure) := Finset.sum_le_sum (fun j _ =>
          hbound j n hn a.pair a.target a.genuine a.output a.tensor a.smooth a.orbifold a.physical)
        _ = _ := (Finset.sum_mul _ _ _).symm
  choose Ce hCe hbound using hside
  refine ⟨Ce,hCe,?_⟩
  intro side n hn x y hy hout T hT hOrb hphysical
  exact hbound side n hn ⟨x,y,hy,hout,T,hT,hOrb,hphysical⟩

#print axioms actualReferencePair_two_end_energy_of_ordinary_patches
end KnotHolonomy.ContractRevision20261030.ActualReferencePairTailEnergyAssembly
end
