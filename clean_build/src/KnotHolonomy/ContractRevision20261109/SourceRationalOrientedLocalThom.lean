import KnotHolonomy.ContractRevision20261109.SourceOrientedFiberModel

/-! Local relative classes obtained from the actual orientation and a fixed
model class.  The open set, local class and positive fibre maps are supplied
internally.  Reflection action and a global choice of frame are not assumed. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Bundle CategoryTheory Set Module Filter TauCeti
open scoped Topology
universe w

namespace KnotHolonomy.ContractRevision20261109.SourceRationalOrientedLocalThom
open SourceOrientedFiberModel

variable {B : Type w} [TopologicalSpace B] {F : Type w}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {E : B → Type w} [TopologicalSpace (TotalSpace F E)]
  [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
  [FiberBundle F E] [VectorBundle ℝ F E]
  {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
  (hι : Fintype.card ι = finrank ℝ F) (o : VectorBundleOrientation F E ι)
  (ω : Orientation ℝ F ι) {R M : ModuleCat.{w} ℚ}
  (g : (TopPair.ofSubset (X := TopCat.of F) ({0}ᶜ : Set F)).singularCohomology
    R ℚ M (finrank ℝ F))

theorem exists_local_oriented_class (c : B) :
    ∃ W : Set B, IsOpen W ∧ c ∈ W ∧ W ⊆ (trivializationAt F E c).baseSet ∧
      ∃ u : (thomPairOver F E W).singularCohomology R ℚ M (finrank ℝ F),
        ∀ b (hb : b ∈ W),
          TopPair.singularCohomologyMap (fiberThomPairOverMap F E hb) _ u =
            orientedFiberClass hι o ω g b := by
  classical
  let e := trivializationAt F E c
  have hc : c ∈ e.baseSet := mem_baseSet_trivializationAt F E c
  obtain ⟨W,hW,hWo,hcW⟩ := eventually_nhds_iff.mp
    ((o.eventually_mapOrientation_eq hι e hc).and (e.open_baseSet.mem_nhds hc))
  have hWe : W ⊆ e.baseSet := fun b hb => (hW b hb).2
  let A := normalizeOrientation hι (e.mapOrientation ι hc (o c)) ω
  let gA := TopPair.singularCohomologyMap A.complZeroPairIso.hom (finrank ℝ F) g
  obtain ⟨u,hu⟩ := e.source_exists_singularCohomology_thomPairOver_fiber ℝ hWe gA
  refine ⟨W,hWo,hcW,hWe,u,?_⟩
  intro b hb
  rw [hu b hb]
  have hread : e.mapOrientation ι (hWe hb) (o b) = e.mapOrientation ι hc (o c) :=
    (hW b hb).1 (hWe hb)
  have hA : Orientation.map ι ((e.continuousLinearEquivAt ℝ b (hWe hb)).trans A).toLinearEquiv
      (o b) = ω := by
    rw [ContinuousLinearEquiv.trans_toLinearEquiv, Orientation.map_trans]
    change Orientation.map ι A.toLinearEquiv (e.mapOrientation ι (hWe hb) (o b)) = ω
    rw [hread]
    exact normalizeOrientation_map hι _ ω
  have h := orientedFiberClass_eq hι o ω g b
    ((e.continuousLinearEquivAt ℝ b (hWe hb)).trans A) hA
  simpa only [ContinuousLinearEquiv.complZeroPairIso_trans, Iso.trans_hom,
    TopPair.singularCohomologyMap_comp_apply] using h

end KnotHolonomy.ContractRevision20261109.SourceRationalOrientedLocalThom
