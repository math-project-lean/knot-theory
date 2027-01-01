import KnotHolonomy.ContractRevision20261021.ASDLinearization

/-!
The E21 background enters the unchanged native deformation expression only through
pointwise endomorphism commutators. Consequently its actual core graph, closure,
realizations and index relation respect equality almost everywhere. No Fredholm
or full-domain realization is assumed or asserted by these congruence results.
-/
noncomputable section
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261021.RepresentativeIndependence
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open ASDSectors
open KnotHolonomy.ContractRevision20261021.ASDLinearization
universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
variable (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
local instance : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
variable {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
  (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
  (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)
  (m : ℕ) (phi : ASDGeometry.Complement G → ℝ)

theorem covariantAction_congr_background
    (a b v : ASDAdjoint.CovariantTensor E 1) (q : ASDGeometry.Complement G)
    (h : a q = b q) (X Y : TangentSpace (𝓡 4) q) (s : E.Fiber q) :
    covariantAction E J g Aref Dref a v q X Y s =
      covariantAction E J g Aref Dref b v q X Y s := by
  simp only [covariantAction, h]

theorem negativeCodifferentialAction_congr_background
    (a b v : ASDAdjoint.CovariantTensor E 1) (q : ASDGeometry.Complement G)
    (h : a q = b q) (s : E.Fiber q) :
    negativeCodifferentialAction E J g Aref Dref a v q s =
      negativeCodifferentialAction E J g Aref Dref b v q s := by
  simp only [negativeCodifferentialAction,
    covariantAction_congr_background E J g Aref Dref a b v q h]

theorem exteriorDerivativeRepresents_congr_background
    (a b v : ASDAdjoint.CovariantTensor E 1)
    (h : ∀ᵐ q ∂μ, a q = b q) (F : KnotHolonomy.ContractRevision20261021.ASDClosedGraph.TwoForm E)
    (ha : ExteriorDerivativeRepresents E J g μ Aref Dref a v F) :
    ExteriorDerivativeRepresents E J g μ Aref Dref b v F := by
  filter_upwards [h, ha] with q hq hF
  intro X Y s
  simpa only [covariantAction_congr_background E J g Aref Dref a b v q hq] using hF X Y s

theorem coreGraph_subset_of_ae_background
    (a b : ASDAdjoint.CovariantTensor E 1) (h : ∀ᵐ q ∂μ, a q = b q) :
    CoreGraph E J atlas g μ Aref Dref m phi a ⊆
      CoreGraph E J atlas g μ Aref Dref m phi b := by
  intro uv huv
  rcases huv with ⟨v, u0, u2, r0, r2, F, h1, h2, h3, h4, h5, h6, h7, h8⟩
  refine ⟨v, u0, u2, r0, r2, F, h1, h2, h3, h4, h5, ?_, ?_, h8⟩
  · exact exteriorDerivativeRepresents_congr_background E J g μ Aref Dref a b _ h F h6
  · filter_upwards [h, h7] with q hq hr
    intro s
    simpa only [negativeCodifferentialAction_congr_background E J g Aref Dref a b _ q hq]
      using hr s

theorem coreGraph_eq_of_ae_background
    (a b : ASDAdjoint.CovariantTensor E 1) (h : ∀ᵐ q ∂μ, a q = b q) :
    CoreGraph E J atlas g μ Aref Dref m phi a =
      CoreGraph E J atlas g μ Aref Dref m phi b := by
  apply Set.Subset.antisymm
  · exact coreGraph_subset_of_ae_background E J atlas g μ Aref Dref m phi a b h
  · apply coreGraph_subset_of_ae_background E J atlas g μ Aref Dref m phi b a
    filter_upwards [h] with q hq
    exact hq.symm

theorem closedGraph_eq_of_ae_background
    (a b : ASDAdjoint.CovariantTensor E 1) (h : ∀ᵐ q ∂μ, a q = b q) :
    ClosedGraph E J atlas g μ Aref Dref m phi a =
      ClosedGraph E J atlas g μ Aref Dref m phi b := by
  unfold ClosedGraph
  rw [coreGraph_eq_of_ae_background E J atlas g μ Aref Dref m phi a b h]

theorem representativeIndependenceGoal :
    RepresentativeIndependenceGoal E J atlas g μ Aref Dref m phi := by
  intro a b h
  exact closedGraph_eq_of_ae_background E J atlas g μ Aref Dref m phi a b h

theorem realizes_iff_of_ae_background
    (a b : ASDAdjoint.CovariantTensor E 1) (h : ∀ᵐ q ∂μ, a q = b q)
    (P : Submodule ℝ (SourceSpace μ m)) (Q : Submodule ℝ (TargetSpace μ m))
    (L : P →L[ℝ] Q) :
    Realizes E J atlas g μ Aref Dref m phi a P Q L ↔
      Realizes E J atlas g μ Aref Dref m phi b P Q L := by
  simp only [Realizes, closedGraph_eq_of_ae_background E J atlas g μ Aref Dref m phi a b h]

theorem fredholmGoal_iff_of_ae_background
    (a b : ASDAdjoint.CovariantTensor E 1) (h : ∀ᵐ q ∂μ, a q = b q) :
    FredholmGoal E J atlas g μ Aref Dref m phi a ↔
      FredholmGoal E J atlas g μ Aref Dref m phi b := by
  simp only [FredholmGoal, realizes_iff_of_ae_background E J atlas g μ Aref Dref m phi a b h]

theorem indexRelation_iff_of_ae_background
    (a b : ASDAdjoint.CovariantTensor E 1) (h : ∀ᵐ q ∂μ, a q = b q) (i : ℤ) :
    IndexRelation E J atlas g μ Aref Dref m phi a i ↔
      IndexRelation E J atlas g μ Aref Dref m phi b i := by
  simp only [IndexRelation, realizes_iff_of_ae_background E J atlas g μ Aref Dref m phi a b h]

#print axioms covariantAction_congr_background
#print axioms negativeCodifferentialAction_congr_background
#print axioms exteriorDerivativeRepresents_congr_background
#print axioms coreGraph_subset_of_ae_background
#print axioms coreGraph_eq_of_ae_background
#print axioms closedGraph_eq_of_ae_background
#print axioms representativeIndependenceGoal
#print axioms realizes_iff_of_ae_background
#print axioms fredholmGoal_iff_of_ae_background
#print axioms indexRelation_iff_of_ae_background

end KnotHolonomy.ContractRevision20261021.RepresentativeIndependence
