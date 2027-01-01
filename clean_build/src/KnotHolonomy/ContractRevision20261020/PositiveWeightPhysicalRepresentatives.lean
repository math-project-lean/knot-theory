import KnotHolonomy.ContractRevision20261020.PositiveWeightTensorReconstruction
import KnotHolonomy.ContractRevision20261020.PositiveWeightRepresentativeIndependence

/-! Every member of the original completion has a genuine pointwise tensor
representative. Equality and the native graph are independent of its choice. -/
noncomputable section
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativePhysicalRepresentatives
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open ASDSectors ASDDomains
universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
local instance : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
variable {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
  (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
  (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref)

theorem physicalRealizationGoal (degree k : ℕ)
    (phi : ASDGeometry.Complement G → ℝ) :
    RealizationGoal E J atlas g μ Aref Dref degree k phi := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro u
  obtain ⟨a, ha⟩ := NativeMetricCoordinates.actualWeightedTensor_one_surjective
    ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) g coefficientBasis degree
      (fun q => phi q • (zeroJet E J atlas g μ Aref Dref degree k u) q)
  refine ⟨a, ?_⟩
  exact Filter.Eventually.of_forall (fun q => congrFun ha q)

theorem physicalRealization_ae_unique (degree k : ℕ)
    (phi : ASDGeometry.Complement G → ℝ)
    (u : Sobolev E J atlas g μ Aref Dref degree k)
    (a b : ASDAdjoint.CovariantTensor E degree)
    (ha : PhysicalRealization E J atlas g μ Aref Dref degree k phi u a)
    (hb : PhysicalRealization E J atlas g μ Aref Dref degree k phi u b) :
    ∀ᵐ q ∂μ, a q = b q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  have hc := ha.trans hb.symm
  filter_upwards [hc] with q hq
  exact NativeMetricCoordinates.actualWeightedTensor_pointwise_injective
    ASDAdjoint.AdjointModel g coefficientBasis (fun _ => 1) q one_ne_zero a b hq

variable (B : ASDConfiguration.SmoothSU2Connection E)
  (DB : ASDAdjoint.NativeAdjointConnection E J B.val.val)
  (m : ℕ) (phi : ASDGeometry.Complement G → ℝ)

theorem background_representative_exists
    (u : ASDLinearization.Background E J atlas g μ B DB m) :
    ∃ a, ASDLinearization.RepresentsBackground E J atlas g μ B DB m u a :=
  physicalRealizationGoal E J atlas g μ B.val.val DB 1 (m-1) (fun _ => 1) u

theorem background_representatives_ae
    (u : ASDLinearization.Background E J atlas g μ B DB m)
    (a b : ASDAdjoint.CovariantTensor E 1)
    (ha : ASDLinearization.RepresentsBackground E J atlas g μ B DB m u a)
    (hb : ASDLinearization.RepresentsBackground E J atlas g μ B DB m u b) :
    ∀ᵐ q ∂μ, a q = b q :=
  physicalRealization_ae_unique E J atlas g μ B.val.val DB 1 (m-1) (fun _ => 1) u a b ha hb

theorem completedIndexRelation_iff_of_representative
    (u : ASDLinearization.Background E J atlas g μ B DB m)
    (a : ASDAdjoint.CovariantTensor E 1)
    (ha : ASDLinearization.RepresentsBackground E J atlas g μ B DB m u a) (i : ℤ) :
    ASDLinearization.CompletedIndexRelation E J atlas g μ B DB m phi u i ↔
      ASDLinearization.IndexRelation E J atlas g μ B DB m phi a i := by
  constructor
  · intro h
    exact h.2 a ha
  · intro h
    refine ⟨⟨a, ha⟩, ?_⟩
    intro b hb
    exact (NativeRepresentativeIndependence.indexRelation_iff_of_ae_background
      E J atlas g μ B DB m phi a b
        (background_representatives_ae E J atlas g μ B DB m u a b ha hb) i).mp h

theorem completedFredholmGoal_iff_of_representative
    (u : ASDLinearization.Background E J atlas g μ B DB m)
    (a : ASDAdjoint.CovariantTensor E 1)
    (ha : ASDLinearization.RepresentsBackground E J atlas g μ B DB m u a) :
    ASDLinearization.CompletedFredholmGoal E J atlas g μ B DB m phi u ↔
      ASDLinearization.FredholmGoal E J atlas g μ B DB m phi a := by
  constructor
  · intro h
    exact h.2 a ha
  · intro h
    refine ⟨⟨a, ha⟩, ?_⟩
    intro b hb
    exact (NativeRepresentativeIndependence.fredholmGoal_iff_of_ae_background
      E J atlas g μ B DB m phi a b
        (background_representatives_ae E J atlas g μ B DB m u a b ha hb)).mp h

end KnotHolonomy.ContractRevision20261020.NativePhysicalRepresentatives
