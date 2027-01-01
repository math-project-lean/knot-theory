import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC02GenericCollarMetricConstructor
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC02DeckRightTranslation
noncomputable section
set_option autoImplicit false
open Set Filter Bundle Manifold
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open GC02

variable {E H M F K B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace K] (J : ModelWithCorners ℝ F K) [TopologicalSpace B] [ChartedSpace K B]
  [IsManifold J ∞ B] [CompactSpace B] [T2Space B]

/-- The metric-relevant projection of OrdinaryCompactCarrierData. The caller
retains its specified compact oriented smooth atlas and topology verbatim.
A collar supplies bismooth geometry only, not an assumed metric or action. -/
abbrev OrdinaryCompactMetricParams :=
  Option (SignedProductCollarData (M := M) (B := B) I J)

def IsFiniteChartAssembled (g : FibreTensor (M := M) I) : Prop :=
  ∃ (t : Finset M) (w : SmoothPartitionOfUnity t I M univ),
    w.IsSubordinate (fun i : t => (chartAt H i.val).source) ∧
    g = finiteSeedTensor I (finiteMetricSeed E) w

/-- The ordinary auxiliary metric on the specified carrier. The old physical
datum is a separate typed value, retained unchanged; it is not a premise of
any metric proof and is never identified with the auxiliary tensor. -/
structure GC02Data (C : OrdinaryCompactMetricParams (M := M) (B := B) I J)
    {Physical : Type*} (physical : Physical) where
  dimension : Module.finrank ℝ E = 2 ∨ Module.finrank ℝ E = 4
  background : FibreTensor (M := M) I
  background_finite : IsFiniteChartAssembled I background
  background_smooth : ChartSmoothTensorOn I background univ
  metric : FibreTensor (M := M) I
  metric_smooth : ChartSmoothTensorOn I metric univ
  metric_symm : ∀ q u v, metric q u v = metric q v u
  metric_pos : ∀ q v, v ≠ 0 → 0 < metric q v v
  no_collar : C = none → metric = background
  collar_product : ∀ D, C = some D →
    ∃ hB : FibreTensor (M := B) J,
      IsFiniteChartAssembled J hB ∧
      ChartSmoothTensorOn J hB univ ∧
      (∀ q u v, hB q u v = hB q v u) ∧
      (∀ q v, v ≠ 0 → 0 < hB q v v) ∧
      (∀ q ∈ D.toProduct.source, |(D.toProduct q).2| ≤ D.radius / 2 →
        metric q = genericSignedCollarProductPullback I J D.toProduct hB q) ∧
      ∀ᶠ q in nhdsSet D.toProduct.sourceᶜ, metric q = background q
  deck_average_positive : ∀ (G : Type) [Group G] [Fintype G] [MulAction G M],
    (∀ a : G, ContMDiff I I ∞ (fun p : M => a • p)) →
    ∀ q v, v ≠ 0 → 0 < deckAverage I G metric q v v
  retainedPhysical : Physical
  physical_unchanged : retainedPhysical = physical

theorem buildGC02_nonempty (hdim : Module.finrank ℝ E = 2 ∨ Module.finrank ℝ E = 4)
    (C : OrdinaryCompactMetricParams (M := M) (B := B) I J)
    {Physical : Type*} (physical : Physical) :
    Nonempty (GC02Data I J C physical) := by
  obtain ⟨t,w,hw,hsm,hsymm,hpos⟩ := exists_genericFiniteChartMetric I (M := M)
  let g₀ := finiteSeedTensor I (finiteMetricSeed E) w
  have hfinite : IsFiniteChartAssembled I g₀ := ⟨t,w,hw,rfl⟩
  cases C with
  | none =>
    refine ⟨⟨hdim,g₀,hfinite,hsm,g₀,hsm,hsymm,hpos,(fun _ => rfl),?_,?_,physical,rfl⟩⟩
    · intro D h
      cases h
    · intro G _ _ _ h
      exact deckAverage_positive I h g₀ hpos
  | some D =>
    obtain ⟨s,z,hz,hBsm,hBsymm,hBpos,g,hgsm,hgsymm,hgpos,hinner,houter⟩ :=
      exists_genericCollarProductMetric I J D g₀ hsm hsymm hpos
    let hB := finiteSeedTensor J (finiteMetricSeed F) z
    refine ⟨⟨hdim,g₀,hfinite,hsm,g,hgsm,hgsymm,hgpos,?_,?_,?_,physical,rfl⟩⟩
    · intro h
      cases h
    · intro D' h
      cases h
      exact ⟨hB,⟨s,z,hz,rfl⟩,hBsm,hBsymm,hBpos,hinner,houter⟩
    · intro G _ _ _ h
      exact deckAverage_positive I h g hgpos

def buildGC02 (hdim : Module.finrank ℝ E = 2 ∨ Module.finrank ℝ E = 4)
    (C : OrdinaryCompactMetricParams (M := M) (B := B) I J)
    {Physical : Type*} (physical : Physical) : GC02Data I J C physical :=
  Classical.choice (buildGC02_nonempty I J hdim C physical)

def buildGC02NoCollar (hdim : Module.finrank ℝ E = 2 ∨ Module.finrank ℝ E = 4)
    {Physical : Type*} (physical : Physical) :
    GC02Data I I (M := M) (B := M) none physical :=
  buildGC02 I I (M := M) (B := M) hdim none physical

#print axioms buildGC02_nonempty
#print axioms buildGC02
#print axioms buildGC02NoCollar
end KnotHolonomy.ContractRevision20261117.SourceForward0306
