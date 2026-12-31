import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport

noncomputable section
open Set Function Filter Topology Manifold MeasureTheory Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.FixedConeFamilyBridge KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone KnotHolonomy.Unknotting.DiagramEquivalence KnotHolonomy.FullContracts20261013
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise BigOperators Topology
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Family
open KnotHolonomy.Dots.Development.SmoothTorusDescent
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 16500000
set_option maxRecDepth 14000
open KnotHolonomy.Dots.Development.BoundaryTransport (planeToTorus)
open KnotHolonomy.Analysis.SU2BoundaryAngular (transportPhase boundaryTransportMatrix)
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover

open KnotHolonomy.Dots.Development.BoundaryTransport
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open KnotHolonomy.FullContracts20261013.BoundaryFloerGauge
open KnotHolonomy.ProofExecution20261113.B2853CompactTupleTransport
open scoped Classical
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open scoped unitInterval
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open KnotHolonomy.Dots.Development.GaugeGeometry
open scoped ENNReal NNReal ComplexConjugate
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement (act)
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.Geometry

namespace KnotHolonomy.ProofExecution20261113.TheInteriorAveragesGiveAnActualTotallyBoundedOneNormFamilyOnTheThreeBall

universe u


private abbrev E := EuclideanSpace ℝ (Fin 3)
private abbrev Ball := Metric.ball (0 : E) 1
private abbrev ClosedBall := Metric.closedBall (0 : E) 1
private abbrev μ := (volume : Measure E).restrict Ball

private instance : IsFiniteMeasure μ :=
  MeasureTheory.isFiniteMeasure_restrict.2
    (measure_ball_lt_top (μ := (volume : Measure E))).ne

local instance : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩

private lemma dimension : Module.finrank ℝ E = 3 := by
  simp [E]

private lemma cont_integrable_ball {W : Type*} [NormedAddCommGroup W] {F : E → W}
    (h : Continuous F) : Integrable F μ :=
  (h.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E) 1)).mono_set
    Metric.ball_subset_closedBall


private lemma norm_closedBall {x : E} (h : x ∈ ClosedBall) : ‖x‖ ≤ 1 := by
  simpa [ClosedBall] using h


private def bump (ε : ℝ) (hε : 0 < ε) : ContDiffBump (0 : E) where
  rIn := ε / 2
  rOut := ε
  rIn_pos := half_pos hε
  rIn_lt_rOut := half_lt_self hε

private abbrev kernel {ε : ℝ} (hε : 0 < ε) : E → ℝ :=
  (bump ε hε).normed volume

private lemma kernel_zero {ε : ℝ} (hε : 0 < ε) {y : E} (hy : y ∉ Metric.ball 0 ε) :
    kernel hε y = 0 := by
  by_contra h
  have hs : y ∈ Function.support (kernel hε) := h
  rw [(bump ε hε).support_normed_eq (μ := volume)] at hs
  exact hy hs

private def smoothAverage {ε : ℝ} (hε : 0 < ε) (r : ℝ) (F : E → E) (x : E) : E :=
  ∫ y, kernel hε y • F (r • (x - y))

private def toL1 (F : E → E) (hF : Continuous F) : Lp E 1 μ :=
  (memLp_one_iff_integrable.mpr (cont_integrable_ball hF)).toLp F

private lemma lp1_distance {f g : E → E} (hf : MemLp f 1 μ) (hg : MemLp g 1 μ) :
    dist (hf.toLp f) (hg.toLp g) = ∫ x, ‖f x - g x‖ ∂μ := by
  have hd := (hf.sub hg).aestronglyMeasurable
  rw [Lp.dist_def, eLpNorm_congr_ae (hf.coeFn_toLp.sub hg.coeFn_toLp),
    eLpNorm_one_eq_lintegral_enorm hd]
  exact (integral_norm_eq_lintegral_enorm hd).symm

private lemma average_slice {F : E → E} {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r)
    (hfit : r * (1 + ε) < 1) {x : E} (hx : x ∈ ClosedBall) :
    smoothAverage hε r F x = (r ^ 3)⁻¹ • ∫ y, kernel hε (x - r⁻¹ • y) • F y ∂μ := by
  let G : E → E := fun y => kernel hε (x - r⁻¹ • y) • F y
  have hcomp (y : E) : G (r • y) = kernel hε (x - y) • F (r • y) := by
    simp [G, smul_smul, inv_mul_cancel₀ hr.ne']
  calc
    _ = ∫ y : E, kernel hε (x - y) • F (r • y) := by
      unfold smoothAverage
      simpa using (integral_sub_left_eq_self (fun y : E => kernel hε (x - y) • F (r • y))
        (volume : Measure E) x)
    _ = ∫ y : E, G (r • y) := by simp_rw [hcomp]
    _ = (r ^ 3)⁻¹ • ∫ y : E, G y := by
      rw [Measure.integral_comp_smul_of_nonneg _ _ _ (hR := hr.le), dimension]
    _ = _ := by
      congr 1
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      change G y = 0
      have hn : x - r⁻¹ • y ∉ Metric.ball (0 : E) ε := by
        intro hz
        have hnorm : ‖x - r⁻¹ • y‖ < ε := by simpa using hz
        have he : y = r • (x - (x - r⁻¹ • y)) := by simp [smul_smul, mul_inv_cancel₀ hr.ne']
        apply hy
        rw [Metric.mem_ball, dist_zero_right, he, norm_smul_of_nonneg hr.le]
        exact (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hr.le).trans_lt
          ((mul_le_mul_of_nonneg_left (add_le_add (norm_closedBall hx) hnorm.le) hr.le).trans_lt hfit)
      simp [G, kernel_zero hε hn]


private lemma continuous_compact_bound {W : Type*} [NormedAddCommGroup W] {g : E → W}
    (hg : Continuous g) (hK : HasCompactSupport g) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x, ‖g x‖ ≤ A := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  refine ⟨max 0 C, le_max_left _ _, fun x => ?_⟩
  by_cases hx : x ∈ tsupport g
  · exact (hC x hx).trans (le_max_right _ _)
  · have he : g x = 0 := by
      by_contra h
      exact hx (subset_tsupport g h)
    rw [he, norm_zero]
    exact le_max_left _ _

private lemma kernel_bounds {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, ∃ L : ℝ≥0, 0 ≤ A ∧ (∀ x, ‖kernel hε x‖ ≤ A) ∧
      LipschitzWith L (kernel hε) := by
  have hK := (bump ε hε).hasCompactSupport_normed (μ := volume)
  have hρ : ContDiff ℝ ∞ (kernel hε) := (bump ε hε).contDiff_normed
  obtain ⟨A, hA, hbd⟩ := continuous_compact_bound hρ.continuous hK
  obtain ⟨D, hD, hdb⟩ := continuous_compact_bound (hρ.continuous_fderiv (by norm_num))
    (hK.fderiv ℝ)
  refine ⟨A, D.toNNReal, hA, hbd, lipschitzWith_of_nnnorm_fderiv_le
    (hρ.differentiable (by norm_num)) (fun x => ?_)⟩
  exact_mod_cast (show ‖fderiv ℝ (kernel hε) x‖ ≤ ↑D.toNNReal from
    (Real.coe_toNNReal D hD).symm ▸ hdb x)

private lemma norm_integral_smul_le {F : E → E} {g : E → ℝ} (hF : Continuous F)
    (hg : Continuous g) {A : ℝ} (hA : ∀ y, ‖g y‖ ≤ A) :
    ‖∫ y, g y • F y ∂μ‖ ≤ A * ∫ y, ‖F y‖ ∂μ := by
  calc
    _ ≤ ∫ y, ‖g y • F y‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, A * ‖F y‖ ∂μ := by
      apply integral_mono (cont_integrable_ball (hg.smul hF).norm)
        ((cont_integrable_ball hF.norm).const_mul A)
      intro y
      change ‖g y • F y‖ ≤ A * ‖F y‖
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hA y) (norm_nonneg _)
    _ = _ := integral_const_mul _ _

private lemma totallyBounded_of_dist_control {ι X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (f : ι → X) (g : ι → Y) {C : ℝ} (hC : 0 < C)
    (h : ∀ i j, dist (g i) (g j) ≤ C * dist (f i) (f j))
    (hf : TotallyBounded (Set.range f)) : TotallyBounded (Set.range g) := by
  classical
  apply Metric.totallyBounded_iff.mpr
  intro δ hδ
  obtain ⟨S, hS, hfin, hcov⟩ := Metric.finite_approx_of_totallyBounded hf (δ / C) (div_pos hδ hC)
  let pick (x : S) : ι := (hS x.2).choose
  refine ⟨Set.range (fun x : S => g (pick x)), ?_, ?_⟩
  · let := hfin.fintype
    exact Set.finite_range _
  · rintro _ ⟨i, rfl⟩
    obtain ⟨c, hc, hic⟩ := Set.mem_iUnion₂.mp (hcov (Set.mem_range_self i))
    let j := pick ⟨c, hc⟩
    have hj : f j = c := (hS hc).choose_spec
    refine Set.mem_iUnion₂.mpr ⟨g j, ⟨⟨c, hc⟩, rfl⟩, ?_⟩
    have hlt : dist (f i) (f j) < δ / C := by simpa [hj, Metric.mem_ball] using hic
    exact (h i j).trans_lt (by rw [mul_comm]; exact (lt_div_iff₀ hC).mp hlt)

private lemma average_family_totallyBounded {ι : Type*} {F : ι → E → E}
    (hF : ∀ n, Continuous (F n)) {ε r : ℝ}
    (hε : 0 < ε) (hr : 0 < r) (hfit : r * (1 + ε) < 1)
    {M : ℝ} (hbd : ∀ n, ∫ x, ‖F n x‖ ∂μ ≤ M)
    (hS : ∀ n, Continuous (smoothAverage hε r (F n))) :
    let S := fun n => smoothAverage hε r (F n)
    TotallyBounded (Set.range (fun n => toL1 (S n) (hS n))) := by
  dsimp only
  let S := fun n => smoothAverage hε r (F n)
  have hLp (n : ι) : MemLp (S n) 1 μ := memLp_one_iff_integrable.mpr (cont_integrable_ball (hS n))
  let aLp (n : ι) : Lp E 1 μ := (hLp n).toLp (S n)
  obtain ⟨A, L, hA, hb, hL⟩ := kernel_bounds hε
  let R := (r ^ 3)⁻¹
  have hR : 0 ≤ R := by positivity
  have hnorm (n : ι) (x : E) (hx : x ∈ ClosedBall) : ‖S n x‖ ≤ R * A * M := by
    rw [show S n x = _ from average_slice hε hr hfit hx, norm_smul, Real.norm_of_nonneg hR]
    have hib := norm_integral_smul_le (hF n)
      ((bump ε hε).continuous_normed.comp (by fun_prop : Continuous (fun y : E => x - r⁻¹ • y)))
      (fun y => hb (x - r⁻¹ • y))
    change R * ‖_‖ ≤ _
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hib.trans (mul_le_mul_of_nonneg_left (hbd n) hA)) hR
  have hLip (n : ι) (x y : E) (hx : x ∈ ClosedBall) (hy : y ∈ ClosedBall) :
      dist (S n x) (S n y) ≤ (R * L * M) * dist x y := by
    let kx : E → ℝ := fun z => kernel hε (x - r⁻¹ • z)
    let ky : E → ℝ := fun z => kernel hε (y - r⁻¹ • z)
    have hk : Continuous (kernel hε) := (bump ε hε).continuous_normed
    have hcx : Continuous kx := hk.comp (by fun_prop : Continuous (fun z : E => x - r⁻¹ • z))
    have hcy : Continuous ky := hk.comp (by fun_prop : Continuous (fun z : E => y - r⁻¹ • z))
    have hib := norm_integral_smul_le (hF n) (hcx.sub hcy)
      (fun z => show ‖kx z - ky z‖ ≤ (L : ℝ) * dist x y from by
        simpa only [kx, ky, ← dist_eq_norm, dist_sub_right] using
          hL.dist_le_mul (x - r⁻¹ • z) (y - r⁻¹ • z))
    rw [dist_eq_norm, show S n x = _ from average_slice hε hr hfit hx,
      show S n y = _ from average_slice hε hr hfit hy, ← smul_sub, norm_smul,
      Real.norm_of_nonneg hR]
    change R * ‖(∫ z, kx z • F n z ∂μ) - (∫ z, ky z • F n z ∂μ)‖ ≤ _
    have hxI : Integrable (fun z => kx z • F n z) μ := cont_integrable_ball
      (hcx.smul (hF n))
    have hyI : Integrable (fun z => ky z • F n z) μ := cont_integrable_ball
      (hcy.smul (hF n))
    rw [← integral_sub hxI hyI]
    simp_rw [← sub_smul]
    exact (mul_le_mul_of_nonneg_left
      (hib.trans (mul_le_mul_of_nonneg_left (hbd n) (by positivity))) hR).trans_eq (by ring)
  have hCB : IsCompact ClosedBall := isCompact_closedBall _ _
  let : CompactSpace ClosedBall := isCompact_iff_compactSpace.mp hCB
  let B (n : ι) : BoundedContinuousFunction ClosedBall E :=
    BoundedContinuousFunction.mkOfCompact ⟨fun x => S n x, (hS n).comp continuous_subtype_val⟩
  have hEq' : Equicontinuous (fun f : Set.range B => ((f : BoundedContinuousFunction ClosedBall E) : ClosedBall → E)) := by
    apply Metric.equicontinuous_of_continuity_modulus (fun δ => (R * L * M) * δ)
    · have hh : Continuous (fun δ : ℝ => (R * L * M) * δ) := by fun_prop
      simpa only [mul_zero] using hh.tendsto 0
    · rintro x y ⟨f, n, rfl⟩
      exact hLip n x y x.2 y.2
  have hCompact : IsCompact (closure (Set.range B)) :=
    BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : E) (R * A * M))
      (isCompact_closedBall _ _) _ (fun _ x ⟨n, hn⟩ => by
        rw [← hn, Metric.mem_closedBall, dist_zero_right]
        exact hnorm n x x.2) hEq'
  change TotallyBounded (Set.range aLp)
  apply totallyBounded_of_dist_control B aLp (C := μ.real univ + 1) (by
    have h : 0 ≤ μ.real univ := ENNReal.toReal_nonneg
    linarith) _ (totallyBounded_closure.mp hCompact.totallyBounded)
  intro m n
  rw [show aLp m = _ from rfl, show aLp n = _ from rfl, lp1_distance]
  have hh : (∫ x, ‖S m x - S n x‖ ∂μ) ≤ ∫ _ : E, dist (B m) (B n) ∂μ := by
    refine setIntegral_mono_on (cont_integrable_ball ((hS m).sub (hS n)).norm)
      (integrable_const _) Metric.isOpen_ball.measurableSet (fun x hx => ?_)
    have hh := BoundedContinuousFunction.dist_coe_le_dist (f := B m) (g := B n)
      ⟨x, Metric.ball_subset_closedBall hx⟩
    change dist (S m x) (S n x) ≤ dist (B m) (B n) at hh
    exact (dist_eq_norm (S m x) (S n x)) ▸ hh
  rw [integral_const, smul_eq_mul] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)

theorem uniform_inward_average_errors_give_actual_total_boundedness_in_the_one_norm_on_the_free_ball :
  let E := EuclideanSpace ℝ (Fin 3)
    let B := Metric.ball (0 : E) 1
    let μ := (volume : Measure E).restrict B
    let bump := fun (ε : ℝ) (hε : 0 < ε) =>
      (⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩ : ContDiffBump (0 : E))
    let avg := fun (ε : ℝ) (hε : 0 < ε) (r : ℝ) (f : E → E) (x : E) =>
      ∫ y : E, (bump ε hε).normed volume y • f (r • (x - y))
    ∀ S : Set (E → E), (∀ f ∈ S, Continuous f) →
    (∀ δ : ℝ, 0 < δ → ∃ (ε r M : ℝ) (hε : 0 < ε), 3 / 4 ≤ r ∧ r < 1 ∧ r * (1 + ε) < 1 ∧
      ∀ f ∈ S, (∫ x, ‖f x‖ ∂μ) ≤ M ∧ Continuous (avg ε hε r f) ∧
        (∫ x, ‖avg ε hε r f x - f x‖ ∂μ) < δ) →
    TotallyBounded {y : Lp E 1 μ | ∃ f ∈ S, ⇑y =ᵐ[μ] f} := by
  dsimp only
  intro S hS hApprox
  apply Metric.totallyBounded_iff.mpr
  intro δ hδ
  obtain ⟨ε, r, M, hε, hr, _, hfit, hF⟩ := hApprox (δ / 2) (by positivity)
  have hr₀ : 0 < r := by linarith
  let f (i : S) : E → E := i.1
  have hf (i : S) : Continuous (f i) := hS i i.2
  have hs (i : S) : Continuous (smoothAverage hε r (f i)) := (hF i i.2).2.1
  let v (i : S) : Lp E 1 μ := toL1 (smoothAverage hε r (f i)) (hs i)
  have hTB : TotallyBounded (Set.range v) :=
    average_family_totallyBounded hf hε hr₀ hfit (fun i => (hF i i.2).1) hs
  obtain ⟨A, hAfin, hCover⟩ := Metric.totallyBounded_iff.mp hTB (δ / 2) (by positivity)
  refine ⟨A, hAfin, ?_⟩
  rintro z ⟨g, hg, hzg⟩
  let i : S := ⟨g, hg⟩
  have hz : z = toL1 (f i) (hf i) := by
    apply Lp.ext
    exact hzg.trans (MemLp.coeFn_toLp _).symm
  have hClose : dist (v i) z < δ / 2 := by
    rw [hz]
    change dist ((memLp_one_iff_integrable.mpr (cont_integrable_ball (hs i))).toLp
      (smoothAverage hε r (f i)))
      ((memLp_one_iff_integrable.mpr (cont_integrable_ball (hf i))).toLp (f i)) < δ / 2
    rw [lp1_distance]
    exact (hF g hg).2.2
  obtain ⟨c, hc, hic⟩ := Set.mem_iUnion₂.mp (hCover (Set.mem_range_self i))
  refine Set.mem_iUnion₂.mpr ⟨c, hc, ?_⟩
  rw [Metric.mem_ball] at hic ⊢
  have hTri := dist_triangle z (v i) c
  rw [dist_comm] at hClose
  linarith

end KnotHolonomy.ProofExecution20261113.TheInteriorAveragesGiveAnActualTotallyBoundedOneNormFamilyOnTheThreeBall
