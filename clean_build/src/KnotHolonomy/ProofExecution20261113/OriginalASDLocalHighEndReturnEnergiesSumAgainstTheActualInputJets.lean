import KnotHolonomy.ProofExecution20261113.OriginalASDTranslatedEndStripsHaveTheirSameNativeJetEnergyBound
import KnotHolonomy.ProofExecution20261113.OriginalASDLocallyFiniteNativeJetPatchesSumInTheSameClosedDomain

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 520000
set_option maxHeartbeats 28000000
namespace KnotHolonomy.ProofExecution20261113.OriginalASDLocalHighEndReturnEnergiesSumAgainstTheActualInputJets

universe u

open _root_.Topology
open scoped InnerProductSpace
open KnotHolonomy.ProofExecution20261113

private def recordBoundary (stage : String) : IO Unit := do
  let msg := s!"B1471:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn msg
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_75b2aceae39f_B1471_BOUNDARIES.log" .append fun out => do
      out.putStrLn msg
      out.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"

private theorem finite_shell_sum {Ixs : Type*} [DecidableEq Ixs] (I shell : Finset Ixs) :
    (∑ s ∈ I, if s ∈ shell then (1 : ℝ) else 0) ≤ (shell.card : ℝ) := by
  rw [Finset.sum_boole]
  exact_mod_cast Finset.card_le_card (show I.filter (· ∈ shell) ⊆ shell from
    fun _ hs => (Finset.mem_filter.mp hs).2)

run_cmd recordBoundary "FINITE_SHELL_INDICATOR_COUNT"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
theorem the_actual_high_scalar_end_pieces_have_a_joint_square_energy_bound :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let μ := S.measure;
  let cyl := UnitS3 × Completion.PositiveTime;
  let em := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let off := fun e z => em e z ∉ Set.range (Completion.surfaceMap disk);
  ∀ (region : Bool → Set P) (readTime : Bool → P → ℝ),
    (∀ e, IsOpen (region e)) → Disjoint (region false) (region true) →
    (∀ e q, q ∈ region e ↔ ∃ (z : cyl) (hz : off e z),
      1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
    (∀ e q, readTime e q = actualCompletedHeight disk q.val) →
    (∀ e, Continuous (readTime e)) →
    let strip := fun s : Bool × ℕ => {q : P | q ∈ region s.1 ∧
      readTime s.1 q ∈ Set.Ioo ((5/4 : ℝ) + s.2) (13/4 + s.2)};
    let h := S.order-1;
    let K := S.order;
    let Yh := ASDDomains.JetSpace μ 0 h;
    let Xl := ASDDomains.JetSpace μ 0 2;
    let A := ASDDomains.JetSpace μ 1 K;
    let H := ASDDomains.JetSpace μ 0 (K+1);
    let Z := fun p j : ℕ => CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) p j;
    let L := fun p j s => Lp (Z p j) 2 (μ.restrict (strip s));
    let shell : Finset (Bool × ℕ) := {(false,0),(false,1)};
    ∀ (y : Yh) (x : Xl) (a : A),
      ∃ (Yr : ∀ (j : Fin (h+1)) (s : Bool × ℕ), L 0 j.val s)
        (Xr : ∀ (j : Fin 3) (s : Bool × ℕ), L 0 j.val s)
        (Ar : ∀ (j : Fin (K+1)) (s : Bool × ℕ), L 1 j.val s),
        (∀ j s, (fun q : P => Yr j s q) =ᵐ[μ.restrict (strip s)] fun q => y.ofLp j q) ∧
        (∀ j s, (fun q : P => Xr j s q) =ᵐ[μ.restrict (strip s)] fun q => x.ofLp j q) ∧
        (∀ j s, (fun q : P => Ar j s q) =ᵐ[μ.restrict (strip s)] fun q => a.ofLp j q) ∧
        ∀ (c C : ℝ), 0 ≤ C →
          let energy := fun s : Bool × ℕ =>
            (∑ j, ‖Yr j s‖^2) + (∑ j, ‖Xr j s‖^2) +
              c^2 * ((∑ j, ‖Ar j s‖^2) + (if s ∈ shell then (1 : ℝ) else 0));
          ∀ piece : (Bool × ℕ) → H,
            (∀ s, ‖piece s‖^2 ≤ C * energy s) →
            Summable (fun s => ‖piece s‖^2) ∧
            (∑' s, ‖piece s‖^2) ≤ C * (2*‖y‖^2 + 2*‖x‖^2 + c^2*(2*‖a‖^2+2))
:= by
  classical
  intro K₀ disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  intro μ cyl em off region readTime hOpen hDisjoint hRegion hHeight hCont strip
    h K Yh Xl A H Z L shell y x a
  obtain ⟨_,_,restrictJet⟩ :=
    OriginalASDTranslatedEndStripsHaveTheirSameNativeJetEnergyBound.the_actual_two_end_strips_have_overlap_two_and_square_summable_native_jet_reads
      S region readTime hOpen hDisjoint hRegion hHeight hCont
  have restrictFamily (p k : ℕ) (v : ASDDomains.JetSpace μ p k) :
      ∃ slots : ∀ (j : Fin (k+1)) (s : Bool × ℕ), L p j.val s,
        (∀ j s, (fun q : P => slots j s q) =ᵐ[μ.restrict (strip s)] fun q => v.ofLp j q) ∧
        (∀ (I : Finset (Bool × ℕ)), (∑ s ∈ I, ∑ j, ‖slots j s‖^2) ≤ 2 * ‖v‖^2) := by
    have each (j : Fin (k+1)) :
        ∃ r : (s : Bool × ℕ) → L p j.val s,
          (∀ s, (fun q : P => r s q) =ᵐ[μ.restrict (strip s)] fun q => v.ofLp j q) ∧
          (∀ I : Finset (Bool × ℕ), ∑ s ∈ I, ‖r s‖^2 ≤ 2 * ‖v.ofLp j‖^2) := by
      obtain ⟨r,hRead,hSum,_,_⟩ := restrictJet p k j (v.ofLp j)
      exact ⟨r,hRead,hSum⟩
    choose slots hRead hSum using each
    refine ⟨slots,hRead,?_⟩
    intro I
    calc
      (∑ s ∈ I, ∑ j, ‖slots j s‖^2) = ∑ j, ∑ s ∈ I, ‖slots j s‖^2 := Finset.sum_comm
      _ ≤ ∑ j, 2 * ‖v.ofLp j‖^2 := Finset.sum_le_sum fun j _ => hSum j I
      _ = 2 * ‖v‖^2 := by rw [← Finset.mul_sum, ← PiLp.norm_sq_eq_of_L2 _ v]
  obtain ⟨Yr,hYr,hYEnergy⟩ := restrictFamily 0 h y
  obtain ⟨Xr,hXr,hXEnergy⟩ := restrictFamily 0 2 x
  obtain ⟨Ar,hAr,hAEnergy⟩ := restrictFamily 1 K a
  run_tac liftM (recordBoundary "THREE_SAME_DEPENDENT_RESTRICTED_JET_FAMILIES_AND_PILP_BOUNDS")
  refine ⟨Yr,Xr,Ar,hYr,hXr,hAr,?_⟩
  intro c C hC energy piece hPiece
  have hCard : shell.card = 2 := by dsimp only [shell]; decide
  have hShell (I : Finset (Bool × ℕ)) :
      (∑ s ∈ I, if s ∈ shell then (1 : ℝ) else 0) ≤ 2 := by
    simpa only [hCard, Nat.cast_ofNat] using finite_shell_sum I shell
  have hEnergy (I : Finset (Bool × ℕ)) :
      (∑ s ∈ I, energy s) ≤ 2*‖y‖^2 + 2*‖x‖^2 + c^2*(2*‖a‖^2 + 2) := calc
    _ = (∑ s ∈ I, ∑ j, ‖Yr j s‖^2) + (∑ s ∈ I, ∑ j, ‖Xr j s‖^2) +
        c^2 * ((∑ s ∈ I, ∑ j, ‖Ar j s‖^2) + (∑ s ∈ I, if s ∈ shell then (1 : ℝ) else 0)) := by
      simp only [energy, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ _ := add_le_add (add_le_add (hYEnergy I) (hXEnergy I))
      (mul_le_mul_of_nonneg_left (add_le_add (hAEnergy I) (hShell I)) (sq_nonneg c))
  have hFinite (I : Finset (Bool × ℕ)) :
      (∑ s ∈ I, ‖piece s‖^2) ≤ C * (2*‖y‖^2 + 2*‖x‖^2 + c^2*(2*‖a‖^2+2)) := calc
    _ ≤ ∑ s ∈ I, C * energy s := Finset.sum_le_sum fun s _ => hPiece s
    _ = C * (∑ s ∈ I, energy s) := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (hEnergy I) hC
  run_tac liftM (recordBoundary "EXACT_TWO_SHELL_TERMS_AND_UNIFORM_FINITE_PIECE_ENERGY")
  have hSum : Summable (fun s => ‖piece s‖^2) :=
    summable_of_sum_le (fun s => sq_nonneg ‖piece s‖) hFinite
  exact ⟨hSum,hSum.tsum_le_of_sum_le hFinite⟩

run_cmd recordBoundary "ACTUAL_HIGH_RETURN_ENERGIES_SUM_WITH_THE_LITERAL_JET_NORM_BOUND"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDLocalHighEndReturnEnergiesSumAgainstTheActualInputJets
