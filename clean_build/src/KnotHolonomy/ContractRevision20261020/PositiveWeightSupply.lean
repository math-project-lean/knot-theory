import KnotHolonomy.ContractRevision20261020.PositiveWeightLocalInverse

/-!
Positive-weight construction on the unchanged completion and atlas.

The exponential construction below is a conditional analytic lemma, not an
inhabitant of the revised Task0306.FullContract.  The remaining reducible-end
obligation is the existence of an actual EndLogProfile on this same atlas.
No profile existence, Fredholm conclusion, uniform positive lower bound, or
bounded reciprocal is added to the original Input.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261020.ASDDomains
universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
variable (E : ASDSectors.FramedSU2Bundle.{u} d G)
variable {nu : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E nu omega)

/-- A scalar profile on the SAME complement and SAME atlas.  This is a named
remaining construction obligation, not a new hypothesis of Task0306.Input.
The exact tail is delta(side)*t in the reducible branch and zero otherwise. -/
def EndLogProfile (reducible : Bool → Prop) (delta : Bool → ℝ)
    (rho : ASDGeometry.Complement G → ℝ) : Prop := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  classical
  exact ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ rho ∧
    (∀ q, 0 ≤ rho q) ∧
    (∀ side, reducible side → 0 < delta side) ∧
    (∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime)
      (ht : 1 < p.2.val)
      (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d)),
      rho (ASDGeometry.endPoint G side p hp) =
        if reducible side then delta side * p.2.val else 0) ∧
    KnotHolonomy.FullContracts20261013.ASDDomains.OrbifoldScalar E atlas rho

/-- The SAME old scalar lift f produces exp(-f); positivity is proved at every
point of the full uniformizing source, including its singular axis. -/
theorem positiveOrbifoldScalar_exp_neg
    {rho : ASDGeometry.Complement G → ℝ}
    (hrho : KnotHolonomy.FullContracts20261013.ASDDomains.OrbifoldScalar E atlas rho) :
    PositiveOrbifoldScalar E atlas (fun q => Real.exp (-rho q)) := by
  intro s
  obtain ⟨f, hsmooth, hmatch, hdeck⟩ := hrho s
  refine ⟨fun z => Real.exp (-f z), ?_, ?_, ?_, ?_⟩
  · exact Real.contDiff_exp.comp_contDiffOn hsmooth.neg
  · intro z
    exact congrArg (fun x : ℝ => Real.exp (-x)) (hmatch z)
  · intro k z hz
    exact congrArg (fun x : ℝ => Real.exp (-x)) (hdeck k z hz)
  · intro z _hz
    exact Real.exp_pos _

/-- Explicit construction, with the original bound and exact t>1 tails.
This does not assert that a profile exists for every geometric Raw. -/
theorem regularEndRescalingCondition_exp_neg
    {reducible : Bool → Prop} {delta : Bool → ℝ}
    {rho : ASDGeometry.Complement G → ℝ}
    (h : EndLogProfile E atlas reducible delta rho) :
    RegularEndRescalingCondition E atlas reducible delta (fun q => Real.exp (-rho q)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  classical
  obtain ⟨hsmooth, hnonneg, hdelta, htail, horbifold⟩ := h
  refine ⟨?_, positiveOrbifoldScalar_exp_neg E atlas horbifold⟩
  refine ⟨Real.contDiff_exp.contMDiff.comp hsmooth.neg, ?_, hdelta, ?_⟩
  · intro q
    exact ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hnonneg q))⟩
  · intro side p ht hp
    change Real.exp (-rho (ASDGeometry.endPoint G side p hp)) = _
    rw [htail side p ht hp]
    by_cases hr : reducible side
    · simp only [if_pos hr, neg_mul]
    · simp only [if_neg hr, neg_zero, Real.exp_zero]

/-- A positive scalar has the SAME logarithmic lift -log(f).  No global
reciprocal estimate is needed: smoothness is local where f is nonzero. -/
theorem orbifoldScalar_neg_log
    {phi : ASDGeometry.Complement G → ℝ}
    (h : PositiveOrbifoldScalar E atlas phi) :
    KnotHolonomy.FullContracts20261013.ASDDomains.OrbifoldScalar
      E atlas (fun q => -Real.log (phi q)) := by
  intro s
  obtain ⟨f, hsmooth, hmatch, hdeck⟩ := positiveOrbifoldScalar_log E atlas h s
  refine ⟨fun z => -f z, hsmooth.neg, ?_, ?_⟩
  · intro z
    exact congrArg Neg.neg (hmatch z)
  · intro k z hz
    exact congrArg Neg.neg (hdeck k z hz)

/-- Converse with the exact original delta, branches, and full open tails. -/
theorem endLogProfile_neg_log
    {reducible : Bool → Prop} {delta : Bool → ℝ}
    {phi : ASDGeometry.Complement G → ℝ}
    (h : RegularEndRescalingCondition E atlas reducible delta phi) :
    EndLogProfile E atlas reducible delta (fun q => -Real.log (phi q)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  classical
  obtain ⟨hend, horbifold⟩ := h
  obtain ⟨hsmooth, hbounds, hdelta, htail⟩ := hend
  refine ⟨?_, ?_, hdelta, ?_, orbifoldScalar_neg_log E atlas horbifold⟩
  · apply ContMDiff.neg
    intro q
    exact (Real.contDiffAt_log.mpr (ne_of_gt (hbounds q).1)).contMDiffAt.comp q
      hsmooth.contMDiffAt
  · intro q
    exact neg_nonneg.mpr (Real.log_nonpos (le_of_lt (hbounds q).1) (hbounds q).2)
  · intro side p ht hp
    change -Real.log (phi (ASDGeometry.endPoint G side p hp)) = _
    rw [htail side p ht hp]
    by_cases hr : reducible side
    · simp only [if_pos hr, Real.log_exp, neg_mul, neg_neg]
    · simp only [if_neg hr, Real.log_one, neg_zero]

/-- Exact equivalence for the EXISTENCE subproblem only.  This is not an
equivalence between the original and revised 03.06 universal contracts. -/
theorem exists_regularEndRescalingCondition_iff_exists_endLogProfile
    (reducible : Bool → Prop) (delta : Bool → ℝ) :
    (∃ phi, RegularEndRescalingCondition E atlas reducible delta phi) ↔
      ∃ rho, EndLogProfile E atlas reducible delta rho := by
  constructor
  · rintro ⟨phi, hphi⟩
    exact ⟨fun q => -Real.log (phi q), endLogProfile_neg_log E atlas hphi⟩
  · rintro ⟨rho, hrho⟩
    exact ⟨fun q => Real.exp (-rho q), regularEndRescalingCondition_exp_neg E atlas hrho⟩

/-- Actual unconditional positive scalar, on every specified atlas. -/
theorem positiveOrbifoldScalar_const
    (c : ℝ) (hc : 0 < c) :
    PositiveOrbifoldScalar E atlas (fun _ => c) := by
  intro s
  exact ⟨fun _ => c, contDiffOn_const, fun _ => rfl, fun _ _ _ => rfl, fun _ _ => hc⟩

/-- The entirely irreducible branch has the actual weight phi=1.  This lemma
does not solve Task0306's all-reducible admission (fun _ => True). -/
theorem regularEndRescalingCondition_one
    {reducible : Bool → Prop} (hirreducible : ∀ side, ¬ reducible side)
    (delta : Bool → ℝ) :
    RegularEndRescalingCondition E atlas reducible delta (fun _ => 1) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  classical
  refine ⟨?_, positiveOrbifoldScalar_const E atlas 1 zero_lt_one⟩
  refine ⟨contMDiff_const, fun _ => ⟨zero_lt_one, le_rfl⟩, ?_, ?_⟩
  · intro side hr
    exact False.elim (hirreducible side hr)
  · intro side p ht hp
    simp only [if_neg (hirreducible side)]

end KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
