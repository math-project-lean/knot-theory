import Lean
import KnotHolonomy.ProofExecution20261113.OriginalCompactBodyAffineAtomFirstJet
import KnotHolonomy.ProofExecution20261113.OriginalNativeCompactInteriorHolonomyEnergy
import KnotHolonomy.ProofExecution20261113.OriginalSharpInteriorBodyTableCommutesWithItsNativeGaugeArrows
import KnotHolonomy.ProofExecution20261113.OriginalFullPerturbedBodyHasItsActualEnergyControl

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalNativeCompactInteriorHolonomyEnergy B2853PhysicalInteriorBudget
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis.FixedCone BoundaryTransport ManifoldConnections
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open OriginalFullPerturbedBodyHasItsActualEnergyControl
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalCompactBodyAffineAtomFirstJet
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open B2853NativeDeterminantFrame B2853ActualPhysicalSelfDualAtom
open scoped Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 650000
open private restrictedFrame from KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction
open private coordinateBasis₂ normalized_frame_matrix_mulVec from
  KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport
open private originalGaugeFrameUnitary actualGaugeFiberUnitary from
  KnotHolonomy.ProofExecution20261113.OriginalCompactBodyAffineAtomFirstJet
open private original_pointwise_zero_tensor_has_zero_old_read from
  KnotHolonomy.ProofExecution20261113.OriginalNativeCompactInteriorHolonomyEnergy
open private affine_core_zero from
  KnotHolonomy.ProofExecution20261113.OriginalSharpInteriorBodyTableCommutesWithItsNativeGaugeArrows
open private smooth_smul from KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace

namespace KnotHolonomy.ProofExecution20261113.OriginalSplitCartanStabilizersKillTheWholeInteriorBody
universe u
variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}

/-- The centralizer computation is over complex matrices; neither a chosen
eigenbasis nor a nonzero off-diagonal entry is a hypothesis. -/
private theorem two_by_two_centralizer (G X : Matrix2)
    (hn : ¬ ∃ c : ℂ, G = c • (1 : Matrix2)) (hx : X * G = G * X) :
    ∃ α β : ℂ, X = α • (1 : Matrix2) + β • G := by
  have h00 := congrArg (fun A : Matrix2 => A 0 0) hx
  have h01 := congrArg (fun A : Matrix2 => A 0 1) hx
  have h10 := congrArg (fun A : Matrix2 => A 1 0) hx
  simp only [Matrix.mul_apply,Fin.sum_univ_two] at h00 h01 h10
  have finish (β : ℂ) (e01 : X 0 1 = β * G 0 1) (e10 : X 1 0 = β * G 1 0)
      (ed : X 0 0 - X 1 1 = β * (G 0 0 - G 1 1)) :
      ∃ α β : ℂ, X = α • (1 : Matrix2) + β • G := by
    refine ⟨X 0 0 - β * G 0 0,β,?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.one_apply, Matrix.smul_apply, e01,e10]
    all_goals linear_combination -ed
  by_cases h : G 0 1 = 0
  · by_cases k : G 1 0 = 0
    · have nd : G 0 0 - G 1 1 ≠ 0 := by
        intro he
        apply hn
        refine ⟨G 1 1,?_⟩
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.one_apply, Matrix.smul_apply, h,k,sub_eq_zero.mp he]
      let β := (X 0 0 - X 1 1) / (G 0 0 - G 1 1)
      refine finish β ?_ ?_ (div_mul_cancel₀ _ nd).symm
      · rw [h,mul_zero]
        apply mul_left_cancel₀ nd
        rw [h] at h01
        linear_combination -h01
      · rw [k,mul_zero]
        apply mul_left_cancel₀ nd
        rw [k] at h10
        linear_combination h10
    · let β := X 1 0 / G 1 0
      have eb : X 1 0 = β * G 1 0 := (div_mul_cancel₀ _ k).symm
      refine finish β ?_ eb ?_
      · apply mul_left_cancel₀ k
        linear_combination h00 + G 0 1 * eb
      · apply mul_left_cancel₀ k
        linear_combination -h10 + (G 0 0 - G 1 1) * eb
  · let β := X 0 1 / G 0 1
    have eb : X 0 1 = β * G 0 1 := (div_mul_cancel₀ _ h).symm
    refine finish β eb ?_ ?_
    · apply mul_left_cancel₀ h
      linear_combination -h00 + G 1 0 * eb
    · apply mul_left_cancel₀ h
      linear_combination h01 + (G 0 0 - G 1 1) * eb

private theorem commuting_with_one_nonscalar (G U V : SU2)
    (hn : ¬ ∃ c : ℂ, (G : Matrix2) = c • (1 : Matrix2))
    (hu : U = G * U * G⁻¹) (hv : V = G * V * G⁻¹) : U * V = V * U := by
  have hu' : U * G = G * U := by
    simpa only [mul_assoc,inv_mul_cancel,mul_one] using congrArg (fun z => z * G) hu
  have hv' : V * G = G * V := by
    simpa only [mul_assoc,inv_mul_cancel,mul_one] using congrArg (fun z => z * G) hv
  have hm : (V : Matrix2) * (G : Matrix2) = (G : Matrix2) * (V : Matrix2) :=
    congrArg (fun z : SU2 => (z : Matrix2)) hv'
  obtain ⟨α,β,he⟩ := two_by_two_centralizer (G : Matrix2) (U : Matrix2) hn
    (congrArg (fun z : SU2 => (z : Matrix2)) hu')
  apply Subtype.ext
  change (U : Matrix2) * (V : Matrix2) = (V : Matrix2) * (U : Matrix2)
  rw [he,add_mul,mul_add,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,mul_smul_comm,
    one_mul,mul_one,hm]

private theorem nonscalar_in_every_actual_frame (S : ASDSetup.Raw.{u} disk ν omega)
    (g : ASDConfiguration.SmoothGauge S.bundle) (f q : PhysicalPoint S)
    (hn : ¬ ∃ c : ℂ, ∀ w : S.bundle.Fiber q, g.map q w = c • w) :
    ¬ ∃ c : ℂ, (originalGaugeInNormalizedBodyFrameGroup S g f q : Matrix2) =
      c • (1 : Matrix2) := by
  rintro ⟨c,hc⟩
  apply hn
  refine ⟨c,?_⟩
  intro w
  let E := restrictedFrame S.bundle f q
  let U := originalGaugeFrameUnitary S g f q
  let G := originalGaugeInNormalizedBodyFrameGroup S g f q
  have hw : U (E w) = E (g.map q w) := by
    change E (g.map q (E.symm (E w))) = _
    rw [E.symm_apply_apply]
  apply E.injective
  rw [map_smul,← hw]
  ext i
  calc
    (U (E w)) i = ∑ k : Fin 2, (G : Matrix2) i k * E w k :=
      normalized_frame_matrix_mulVec U (E w) i
    _ = (c • E w) i := by
      dsimp only [G]
      rw [hc]
      simp [Matrix.smul_apply, Matrix.one_apply, ite_mul]

def ExpectedActualCommutingAffineLoopAtomsB3042 : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ (X : Atom S) (a v : ASDAdjoint.CovariantTensor S.bundle 1)
      (F : NativeAffineAtomCharts S X a v) (g : ASDConfiguration.SmoothGauge S.bundle),
    ASDConfiguration.Intertwines S.bundle g (F.A 0) (F.A 0) →
    ActualNativeDirectionConjugates S g v v →
    (∀ q : PhysicalPoint S, ¬ ∃ c : ℂ, ∀ w : S.bundle.Fiber q, g.map q w = c • w) →
    (∀ z : Fin X.arity → SU2, (∀ i j, z i * z j = z j * z i) → X.Φ z = 0) →
    ∀ t : ℝ, ASDConfiguration.Intertwines S.bundle g (F.A t) (F.A t) ∧
      (∀ q ∈ tsupport X.ζ,
        let H := fun i => nativeAffineLoopHolonomy S X a v F q i t
        (∀ i j, H i * H j = H j * H i) ∧ X.Φ H = 0) ∧
      ∀ T : ASDClosedGraph.TwoForm S.bundle,
        fixedPhysicalAtomRead S X (F.A t) T → ∀ q, T q = 0

theorem the_same_original_affine_loops_commute_and_the_actual_fixed_atoms_vanish :
    ExpectedActualCommutingAffineLoopAtomsB3042.{u} := by
  intro K disk ν omega S
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro X a v F g hg hv hn hΦ t
  have hi := the_true_base_intertwiner_intertwines_the_entire_native_affine_family
    S X a v a v F F g hg hv t
  have ht := the_same_actual_body_loops_transform_by_one_native_basepoint_gauge
    S X a v a v F F g hg hv t
  let H := fun q i => nativeAffineLoopHolonomy S X a v F q i t
  have hp (q : PhysicalPoint S) (hq : q ∈ tsupport X.ζ) :
      (∀ i j, H q i * H q j = H q j * H q i) ∧ X.Φ (H q) = 0 := by
    let G := originalGaugeInNormalizedBodyFrameGroup S g X.frameChart q
    have hns := nonscalar_in_every_actual_frame S g X.frameChart q (hn q)
    have hpair (i j : Fin X.arity) := commuting_with_one_nonscalar G (H q i) (H q j)
      hns (ht q hq i) (ht q hq j)
    exact ⟨hpair,hΦ (H q) hpair⟩
  refine ⟨hi,hp,?_⟩
  intro T hT q
  have he : T = physicalBodyAffineValue S X a v F t :=
    (same_fixed_physical_atom_read_descends_from_every_actual_transport_chart
      S X (F.A t) T hT (F.C t)).trans
      (same_fixed_physical_atom_read_descends_from_every_actual_transport_chart
        S X (F.A t) _ (native_body_affine_value_is_B2853_actual_fixed_read
          S X a v F t) (F.C t)).symm
  rw [he]
  by_cases hq : q ∈ tsupport X.ζ
  · have hz := (hp q hq).2
    dsimp only [H] at hz
    apply ContinuousAlternatingMap.ext
    intro w
    simp [physicalBodyAffineValue,localBodyAtom,hz,ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.smulRight_apply]
  · have hz : X.ζ q = 0 := Function.notMem_support.mp fun h => hq (subset_closure h)
    exact actualInChartAtom_zero S X.ζ X.η _ q hz

def ExpectedActualWholeBodyZeroOnSplitCartanB3042 : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    ∀ (X : ℕ → Atom S) (value : ℕ → ℝ≥0) (further : ℕ → ℕ → ℝ≥0)
      (B : ℕ → ℝ≥0) (Ω : ActualCore S → Coefficients → PhysicalBodyRead S),
    sharpBodyTable S X value further B Ω →
    (∀ i (z : Fin (X i).arity → SU2), (∀ j k, z j * z k = z k * z j) → (X i).Φ z = 0) →
    ∀ (a : ActualCore S) (A : ASDConfiguration.SmoothSU2Connection S.bundle)
      (g : ASDConfiguration.SmoothGauge S.bundle), A.val.val = coreConnection S a →
    ASDConfiguration.Intertwines S.bundle g A A →
    (∀ q : PhysicalPoint S, ¬ ∃ c : ℂ, ∀ w : S.bundle.Fiber q, g.map q w = c • w) →
    (∀ b : Coefficients, Ω a b = 0) ∧
    ∀ v : ASDAdjoint.CovariantTensor S.bundle 1,
      ActualSmoothPhysicalDirection S v → ActualNativeDirectionConjugates S g v v →
      ∀ (t : ℝ) (a' : ActualCore S),
        coreConnection S a' = CobordismPerturbations.nativeAffineFamily S a.val.val v t →
        ∀ b : Coefficients, Ω a' b = 0

theorem the_original_summed_interior_body_vanishes_on_the_entire_split_cartan_line :
    ExpectedActualWholeBodyZeroOnSplitCartanB3042.{u} := by
  intro K disk ν omega S
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) := FramedSU2Bundle.normedFiber S.bundle
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) := FramedSU2Bundle.hermitianFiber S.bundle
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) := FramedSU2Bundle.realNormedFiber S.bundle
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) := FramedSU2Bundle.scalarTower S.bundle
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) := fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) := fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  intro X value further B Ω hTable hΦ a A g hA hg hn
  have vanish (a₁ : ActualCore S) (A₁ : ASDConfiguration.SmoothSU2Connection S.bundle)
      (hA₁ : A₁.val.val = coreConnection S a₁) (hg₁ : ASDConfiguration.Intertwines S.bundle g A₁ A₁) :
      ∀ b : Coefficients, Ω a₁ b = 0 := by
    have ha : ActualSmoothPhysicalDirection S a₁.val.val := a₁.val.property.1
    have hz : ActualSmoothPhysicalDirection S (0 : ASDAdjoint.CovariantTensor S.bundle 1) := by
      have hzero := smooth_smul S.bundle S.adjoint a₁.val.val ha 0
      rw [zero_smul] at hzero
      exact hzero
    have h₀ : ActualNativeDirectionConjugates S g 0 0 := by
      apply (actual_native_direction_conjugates_iff_the_same_physical_fiber_adjoint_action
        S g (X 0).frameChart 0 0).2
      intro p v
      simp
    obtain ⟨A₂,T,H,hA₂,hT,_,_,hr,hs,_,_⟩ := hTable.2.2 a₁
    have hHz (i : ℕ) : H i = 0 := by
      obtain ⟨F⟩ := the_actual_affine_interior_atom_has_one_simultaneous_native_chart
        S (X i) a₁.val.val 0 ha hz
      have e := affine_core_zero S a₁ (X i) F A₁ hA₁
      have e' := affine_core_zero S a₁ (X i) F A₂ hA₂
      have hi : ASDConfiguration.Intertwines S.bundle g (F.A 0) (F.A 0) := by
        rw [e]; exact hg₁
      have he : fixedPhysicalAtomRead S (X i) (F.A 0) (T i) := e'.symm ▸ hT i
      have ht := (the_same_original_affine_loops_commute_and_the_actual_fixed_atoms_vanish
        S (X i) a₁.val.val 0 F g hi h₀ hn (hΦ i) 0).2.2 (T i) he
      apply Lp.ext
      filter_upwards [hr i,Lp.coeFn_zero (ActualReadVector) 2 S.measure] with q hq hq₀
      exact (hq.trans (original_pointwise_zero_tensor_has_zero_old_read S (T i) q
        (ht q))).trans hq₀.symm
    intro b
    have hsum := hs b
    simp only [hHz,smul_zero] at hsum
    exact hsum.unique hasSum_zero
  refine ⟨vanish a A hA hg,?_⟩
  intro v hv hc t a' he
  obtain ⟨F⟩ := the_actual_affine_interior_atom_has_one_simultaneous_native_chart
    S (X 0) a.val.val v a.val.property.1 hv
  have e : F.A 0 = A := by
    apply Subtype.ext
    apply Subtype.ext
    rw [F.native,hA]
    refine congrArg (ASDAdjoint.addToConnection S.bundle S.reference.val.val) ?_
    funext q
    change a.val.val q + (0 : ℝ) • v q = (1 : ℝ) • a.val.val q
    have hz := zero_smul ℝ (v q)
    have hadd := congrArg (fun y => a.val.val q + y) hz
    exact (hadd.trans (add_zero (a.val.val q))).trans (one_smul ℝ (a.val.val q)).symm
  have hi : ASDConfiguration.Intertwines S.bundle g (F.A 0) (F.A 0) := by
    rw [e]; exact hg
  have hit := (the_same_original_affine_loops_commute_and_the_actual_fixed_atoms_vanish
    S (X 0) a.val.val v F g hi hc hn (hΦ 0) t).1
  exact vanish a' (F.A t) ((F.native t).trans he.symm) hit

#print axioms the_same_original_affine_loops_commute_and_the_actual_fixed_atoms_vanish
#print axioms the_original_summed_interior_body_vanishes_on_the_entire_split_cartan_line

end KnotHolonomy.ProofExecution20261113.OriginalSplitCartanStabilizersKillTheWholeInteriorBody
