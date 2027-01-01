import KnotHolonomy.ContractRevision20261021.OrbifoldScalarBumps
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
Actual ambient/full-cover scalar algebra for the direct locally finite
orbifold smoothing construction. Every full lift is the same canonical
composition with the original radius-preserving map. Local finiteness is
transported using continuity, including at the axis; differentiability
there is supplied by the already proved scalar lifts.

This source is a candidate until its own native and fresh audit receipt.
It does not assert the all-jet tensor density theorem.
-/
noncomputable section
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261021.OrbifoldScalarPartition
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261020.NativeAxisCurvatureUniqueness
open KnotHolonomy.ContractRevision20261021.OrbifoldScalarBumps

universe u v
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G)
  {nu : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E nu omega)

/-- A local construction predicate on an actual ambient scalar, not a
replacement for Raw or an extra hypothesis on the final geometric input. -/
def AmbientOrbifoldSmooth (rho : Completion.Ambient d → ℝ) : Prop :=
  (letI := G.ambientCharts
   letI := G.ambientManifold
   ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ rho) ∧
  ∀ s : Completion.Surface d, ContDiffOn ℝ ∞
    (fun z => rho (ASDGeometry.uniformizingMap G nu (atlas.charts s).chart z))
    (ASDGeometry.uniformizingSource G nu (atlas.charts s).chart)

theorem canonical_lifts_of_ambient_continuous_orbifold
    (rho : Completion.Ambient d → ℝ) (hc : Continuous rho)
    (horb : ASDDomains.OrbifoldScalar E atlas (fun q => rho q.val))
    (s : Completion.Surface d) :
    ContDiffOn ℝ ∞
      (fun z => rho (ASDGeometry.uniformizingMap G nu (atlas.charts s).chart z))
      (ASDGeometry.uniformizingSource G nu (atlas.charts s).chart) := by
  obtain ⟨f, hf, hmatch, _⟩ := horb s
  have hcan : ContinuousOn
      (fun z => rho (ASDGeometry.uniformizingMap G nu (atlas.charts s).chart z))
      (ASDGeometry.uniformizingSource G nu (atlas.charts s).chart) := by
    intro z hz
    exact (hc.continuousAt.comp
      (((atlas.charts s).chart.chart.continuousOn.continuousAt
        ((atlas.charts s).chart.chart.open_source.mem_nhds hz)).comp
          (ASDGeometry.normalUniformizingCoordinates_continuous nu).continuousAt)).continuousWithinAt
  apply hf.congr
  apply actualContinuousExtension_unique G nu (atlas.charts s).chart _ f hcan hf.continuousOn
  intro z hz
  exact (hmatch ⟨z, hz⟩).symm

theorem AmbientOrbifoldSmooth.of_original
    {rho : Completion.Ambient d → ℝ}
    (hrho : letI := G.ambientCharts
      letI := G.ambientManifold
      ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ rho)
    (horb : ASDDomains.OrbifoldScalar E atlas (fun q => rho q.val)) :
    AmbientOrbifoldSmooth E atlas rho := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact ⟨hrho, canonical_lifts_of_ambient_continuous_orbifold E atlas rho hrho.continuous horb⟩

theorem AmbientOrbifoldSmooth.to_original {rho : Completion.Ambient d → ℝ}
    (h : AmbientOrbifoldSmooth E atlas rho) :
    ASDDomains.OrbifoldScalar E atlas (fun q => rho q.val) :=
  orbifoldScalar_of_canonical_lifts E atlas rho h.2

theorem ambientOrbifoldSmooth_const (c : ℝ) :
    AmbientOrbifoldSmooth E atlas (fun _ => c) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact ⟨contMDiff_const, fun _ => contDiffOn_const⟩

theorem AmbientOrbifoldSmooth.add {rho eta : Completion.Ambient d → ℝ}
    (hrho : AmbientOrbifoldSmooth E atlas rho) (heta : AmbientOrbifoldSmooth E atlas eta) :
    AmbientOrbifoldSmooth E atlas (fun q => rho q + eta q) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact ⟨hrho.1.add heta.1, fun s => (hrho.2 s).add (heta.2 s)⟩

theorem AmbientOrbifoldSmooth.mul {rho eta : Completion.Ambient d → ℝ}
    (hrho : AmbientOrbifoldSmooth E atlas rho) (heta : AmbientOrbifoldSmooth E atlas eta) :
    AmbientOrbifoldSmooth E atlas (fun q => rho q * eta q) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact ⟨hrho.1.mul heta.1, fun s => (hrho.2 s).mul (heta.2 s)⟩

theorem AmbientOrbifoldSmooth.inv {rho : Completion.Ambient d → ℝ}
    (hrho : AmbientOrbifoldSmooth E atlas rho) (hne : ∀ q, rho q ≠ 0) :
    AmbientOrbifoldSmooth E atlas (fun q => (rho q)⁻¹) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact ⟨hrho.1.inv₀ hne, fun s => (hrho.2 s).inv (fun z _ => hne _)⟩

theorem AmbientOrbifoldSmooth.finset_sum {ι : Type v}
    (t : Finset ι) (rho : ι → Completion.Ambient d → ℝ)
    (h : ∀ i ∈ t, AmbientOrbifoldSmooth E atlas (rho i)) :
    AmbientOrbifoldSmooth E atlas (fun q => ∑ i ∈ t, rho i q) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact ⟨contMDiff_finsetSum (fun i hi => (h i hi).1),
    fun s => ContDiffOn.sum (fun i hi => (h i hi).2 s)⟩

/-- The actual same locally finite sum is smooth in the ordinary manifold
and in every full normal chart. At an axis point only continuity of the
base map is used to select a finite family valid on a neighborhood. -/
theorem AmbientOrbifoldSmooth.finsum {ι : Type v}
    (rho : ι → Completion.Ambient d → ℝ)
    (h : ∀ i, AmbientOrbifoldSmooth E atlas (rho i))
    (hlf : LocallyFinite (fun i => support (rho i))) :
    AmbientOrbifoldSmooth E atlas (fun q => ∑ᶠ i, rho i q) := by
  classical
  letI := G.ambientCharts
  letI := G.ambientManifold
  refine ⟨contMDiff_finsum (fun i => (h i).1) hlf, ?_⟩
  intro s z hz
  let p := ASDGeometry.uniformizingMap G nu (atlas.charts s).chart z
  obtain ⟨N, hN, hfin⟩ := hlf p
  let t := hfin.toFinset
  have hcont : ContinuousAt (ASDGeometry.uniformizingMap G nu (atlas.charts s).chart) z :=
    ((atlas.charts s).chart.chart.continuousOn.continuousAt
      ((atlas.charts s).chart.chart.open_source.mem_nhds hz)).comp
        (ASDGeometry.normalUniformizingCoordinates_continuous nu).continuousAt
  have heq :
      (fun y => ∑ᶠ i, rho i (ASDGeometry.uniformizingMap G nu (atlas.charts s).chart y)) =ᶠ[𝓝 z]
      (fun y => ∑ i ∈ t, rho i (ASDGeometry.uniformizingMap G nu (atlas.charts s).chart y)) := by
    filter_upwards [hcont.preimage_mem_nhds hN] with y hy
    apply finsum_eq_sum_of_support_subset
    intro i hi
    exact hfin.mem_toFinset.mpr ⟨_, hi, hy⟩
  apply ContDiffAt.contDiffWithinAt
  apply ContDiffAt.congr_of_eventuallyEq _ heq
  apply ContDiffAt.sum
  intro i _
  exact ((h i).2 s).contDiffAt ((atlas.charts s).uniformizing_open.mem_nhds hz)

/-- A concrete constructed scalar bump at one actual ambient point. -/
structure ActualBumpAt (p : Completion.Ambient d) where
  val : Completion.Ambient d → ℝ
  smooth : AmbientOrbifoldSmooth E atlas val
  compact : HasCompactSupport val
  nonneg : ∀ q, 0 ≤ val q
  le_one : ∀ q, val q ≤ 1
  plateau : val =ᶠ[𝓝 p] 1

theorem exists_actualBumpAt_subordinate (p : Completion.Ambient d)
    (U : Set (Completion.Ambient d)) (hU : IsOpen U) (hp : p ∈ U) :
    ∃ b : ActualBumpAt E atlas p, tsupport b.val ⊆ U := by
  obtain ⟨rho, hs, hc, hsub, ho, hp, hr⟩ :=
    exists_actualOrbifoldBump E atlas p U hU hp
  exact ⟨⟨rho, AmbientOrbifoldSmooth.of_original E atlas hs ho, hc,
      fun q => (hr q).1, fun q => (hr q).2, hp⟩, hsub⟩

theorem actualBumpAt_nhds_basis (p : Completion.Ambient d)
    (U : Set (Completion.Ambient d)) (hU : U ∈ 𝓝 p) :
    (𝓝 p).HasBasis
      (fun b : ActualBumpAt E atlas p => tsupport b.val ⊆ U)
      (fun b => support b.val) := by
  refine ⟨fun V => ⟨?_, ?_⟩⟩
  · intro hV
    obtain ⟨W, hWsub, hWopen, hpW⟩ := mem_nhds_iff.mp (inter_mem hU hV)
    obtain ⟨b, hb⟩ := exists_actualBumpAt_subordinate E atlas p W hWopen hpW
    exact ⟨b, hb.trans (hWsub.trans inter_subset_left),
      (subset_tsupport b.val).trans (hb.trans (hWsub.trans inter_subset_right))⟩
  · rintro ⟨b, _, hb⟩
    have hsupport : support b.val ∈ 𝓝 p := by
      filter_upwards [b.plateau] with q hq
      change b.val q ≠ 0
      rw [hq]
      exact one_ne_zero
    exact mem_of_superset hsupport hb

/-- Local finite refinement is constructed from the proved actual bump
neighborhood basis. It does not demand a supplied orbifold partition. -/
theorem exists_actualLocallyFiniteBumps
    (U : Completion.Ambient d → Set (Completion.Ambient d))
    (hU : ∀ p, U p ∈ 𝓝 p) :
    ∃ (ι : Type) (c : ι → Completion.Ambient d)
      (b : ∀ i, ActualBumpAt E atlas (c i)),
      (∀ i, tsupport (b i).val ⊆ U (c i)) ∧
      (univ ⊆ ⋃ i, support (b i).val) ∧
      LocallyFinite (fun i => support (b i).val) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI : LocallyCompactSpace (Completion.Ambient d) :=
    ChartedSpace.locallyCompactSpace (Model 4) (Completion.Ambient d)
  obtain ⟨ι, c, b, hb, hcover, hfinite⟩ :=
    refinement_of_locallyCompact_sigmaCompact_of_nhds_basis_set isClosed_univ
      (fun p _ => actualBumpAt_nhds_basis E atlas p (U p) (hU p))
  exact ⟨ι, c, b, fun i => (hb i).2, hcover, hfinite⟩

/-- A countable locally finite family suffices for summable all-jet error
budgets. Countability is obtained from the existing actual second countable
ambient topology, after constructing the local finite bump family. -/
theorem exists_actualCountableLocallyFiniteBumps
    (U : Completion.Ambient d → Set (Completion.Ambient d))
    (hU : ∀ p, U p ∈ 𝓝 p) :
    ∃ (ι : Type) (_ : Countable ι) (c : ι → Completion.Ambient d)
      (b : ∀ i, ActualBumpAt E atlas (c i)),
      (∀ i, tsupport (b i).val ⊆ U (c i)) ∧
      (univ ⊆ ⋃ i, support (b i).val) ∧
      LocallyFinite (fun i => support (b i).val) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientSecondCountable
  obtain ⟨ι, c, b, hsub, hcover, hfinite⟩ := exists_actualLocallyFiniteBumps E atlas U hU
  have hopen : ∀ i, IsOpen (support (b i).val) := by
    intro i
    exact ((b i).smooth.1.continuous.isOpen_preimage _ isOpen_compl_singleton)
  obtain ⟨T, hTc, hT⟩ := TopologicalSpace.isOpen_iUnion_countable (fun i => support (b i).val) hopen
  refine ⟨T, hTc.to_subtype, fun i => c i.val, fun i => b i.val,
    fun i => hsub i.val, ?_, hfinite.comp_injective Subtype.val_injective⟩
  intro p hp
  have hpT : p ∈ ⋃ i ∈ T, support (b i).val := by
    rw [hT]
    exact hcover hp
  obtain ⟨i, hpi⟩ := mem_iUnion.mp hpT
  obtain ⟨hiT, hi⟩ := mem_iUnion.mp hpi
  exact mem_iUnion.mpr ⟨⟨i, hiT⟩, hi⟩

/-- A countable locally finite partition is constructed on the literal
ambient manifold, with compact support in the requested actual neighborhoods
and smooth canonical lift in every original full orbifold chart. The same
functions form the ordinary partition and the orbifold partition. -/
theorem exists_actualOrbifoldPartition
    (U : Completion.Ambient d → Set (Completion.Ambient d))
    (hU : ∀ p, U p ∈ 𝓝 p) :
    ∃ (ι : Type) (_ : Countable ι) (c : ι → Completion.Ambient d)
      (f : PartitionOfUnity ι (Completion.Ambient d)),
      (∀ i, tsupport (f i) ⊆ U (c i)) ∧
      (∀ i, HasCompactSupport (f i)) ∧
      (∀ i, AmbientOrbifoldSmooth E atlas (f i)) := by
  classical
  letI := G.ambientCharts
  letI := G.ambientManifold
  obtain ⟨ι, hcount, c, b, hsub, hcover, hfinite⟩ :=
    exists_actualCountableLocallyFiniteBumps E atlas U hU
  let rho : ι → Completion.Ambient d → ℝ := fun i => (b i).val
  let total : Completion.Ambient d → ℝ := fun p => ∑ᶠ i, rho i p
  have htotal : AmbientOrbifoldSmooth E atlas total :=
    AmbientOrbifoldSmooth.finsum E atlas rho (fun i => (b i).smooth) hfinite
  have hpositive : ∀ p, 0 < total p := by
    intro p
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover (mem_univ p))
    have hposi : 0 < rho i p := lt_of_le_of_ne ((b i).nonneg p) (Ne.symm hi)
    have hfin : (support (fun j => rho j p)).Finite := hfinite.point_finite p
    have hs : support (fun j => rho j p) ⊆ hfin.toFinset := by
      intro j hj
      exact hfin.mem_toFinset.mpr hj
    change 0 < ∑ᶠ j, rho j p
    rw [finsum_eq_sum_of_support_subset _ hs]
    exact hposi.trans_le (Finset.single_le_sum (fun j _ => (b j).nonneg p)
      (hfin.mem_toFinset.mpr hi))
  let chi : ι → Completion.Ambient d → ℝ := fun i p => rho i p * (total p)⁻¹
  have hchi : ∀ i, AmbientOrbifoldSmooth E atlas (chi i) := by
    intro i
    exact AmbientOrbifoldSmooth.mul E atlas (b i).smooth
      (AmbientOrbifoldSmooth.inv E atlas htotal (fun p => (hpositive p).ne'))
  have hsupport : ∀ i, support (chi i) ⊆ support (rho i) := by
    intro i p hp hzero
    exact hp (by simp only [chi, hzero, zero_mul])
  have htsupport : ∀ i, tsupport (chi i) ⊆ tsupport (rho i) :=
    fun i => closure_mono (hsupport i)
  have hsum : ∀ p, ∑ᶠ i, chi i p = 1 := by
    intro p
    have hfin : (support (fun i => rho i p)).Finite := hfinite.point_finite p
    let t := hfin.toFinset
    have hrho : support (fun i => rho i p) ⊆ t := by
      intro i hi
      exact hfin.mem_toFinset.mpr hi
    have hchisub : support (fun i => chi i p) ⊆ t := by
      intro i hi
      exact hrho (hsupport i hi)
    calc
      ∑ᶠ i, chi i p = ∑ i ∈ t, chi i p := finsum_eq_sum_of_support_subset _ hchisub
      _ = (∑ i ∈ t, rho i p) * (total p)⁻¹ := (Finset.sum_mul _ _ _).symm
      _ = total p * (total p)⁻¹ := by
        rw [← finsum_eq_sum_of_support_subset _ hrho]
      _ = 1 := mul_inv_cancel₀ (hpositive p).ne'
  let f : PartitionOfUnity ι (Completion.Ambient d) := {
    toFun := fun i => ⟨chi i, (hchi i).1.continuous⟩
    locallyFinite' := hfinite.subset hsupport
    nonneg' := fun i p => mul_nonneg ((b i).nonneg p) (inv_nonneg.mpr (hpositive p).le)
    sum_eq_one' := fun p _ => hsum p
    sum_le_one' := fun p => (hsum p).le
  }
  refine ⟨ι, hcount, c, f, ?_, ?_, hchi⟩
  · intro i
    exact (htsupport i).trans (hsub i)
  · intro i
    exact (b i).compact.of_isClosed_subset (isClosed_tsupport _) (htsupport i)

#print axioms canonical_lifts_of_ambient_continuous_orbifold
#print axioms AmbientOrbifoldSmooth.of_original
#print axioms AmbientOrbifoldSmooth.to_original
#print axioms AmbientOrbifoldSmooth.finsum
#print axioms exists_actualCountableLocallyFiniteBumps
#print axioms exists_actualOrbifoldPartition

end KnotHolonomy.ContractRevision20261021.OrbifoldScalarPartition
