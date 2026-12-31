import KnotHolonomy.ProofExecution20261113.OriginalFixedAxisHasItsEquivariantNativeTubeCharts
import KnotHolonomy.ProofExecution20261113.OriginalMatrixTransportHasItsVolterraInverse
import KnotHolonomy.ProofExecution20261113.OriginalCompactTimeCoefficientCurriesSmoothly
import KnotHolonomy.ProofExecution20261113.OriginalNormalConnectionHasItsLocallySmoothTimeCoefficient

noncomputable section
open Set Filter Function
open scoped ContDiff Matrix Matrix.Norms.Elementwise _root_.Topology BigOperators Interval
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000

namespace KnotHolonomy.ProofExecution20261113.OriginalNormalConnectionHasItsSmoothVolterraTransport

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B862:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_737fe0204bb2_B862_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B862" then
    IO.FS.withFile "B862_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"

universe u v w

private abbrev TimeInterval := Set.Icc (0 : ℝ) 1
private abbrev Time := ↥TimeInterval
private abbrev Domain := S4StereographicMetric.E4

private theorem timeCompact : CompactSpace Time :=
  isCompact_iff_compactSpace.mp (isCompact_Icc : IsCompact TimeInterval)

attribute [local instance] timeCompact

private theorem coefficientPaths {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {D : Set Domain} {C : ℝ → Domain → F}
    (hTime : ∀ x ∈ D, ContinuousOn (fun t => C t x) TimeInterval)
    (hLocal : ∀ x ∈ D, ∃ (U : Set Domain) (A₀ : ℝ × Domain → F),
      IsOpen U ∧ x ∈ U ∧ U ⊆ D ∧ ContDiff ℝ ∞ A₀ ∧
        ∀ t ∈ TimeInterval, ∀ y ∈ U, A₀ (t,y) = C t y) :
    ∃ c : Domain → BoundedContinuousFunction Time F,
      (∀ x ∈ D, ContDiffAt ℝ ∞ c x) ∧
      ∀ x ∈ D, ∀ t : Time, c x t = C t.val x := by
  classical
  let c (x : Domain) : BoundedContinuousFunction Time F :=
    if hx : x ∈ D then
      BoundedContinuousFunction.mkOfCompact
        ⟨fun t => C t.val x, continuousOn_iff_continuous_domRestrict.mp (hTime x hx)⟩
    else 0
  have hcRead (x : Domain) (hx : x ∈ D) (t : Time) : c x t = C t.val x := by
    dsimp only [c]
    rw [dite_eq_left hx]
    rfl
  obtain ⟨_,_,_,hPaths⟩ :=
    OriginalCompactTimeCoefficientCurriesSmoothly.original_compact_time_coefficient_curries_smoothly F
  refine ⟨c,?_,hcRead⟩
  intro x hx
  obtain ⟨U,A₀,hU,hxU,hUD,hA₀,hAgree⟩ := hLocal x hx
  obtain ⟨p,_,hp,_,hpRead,_,_⟩ := hPaths A₀ hA₀
  apply hp.contDiffAt.congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds hxU] with y hy
  apply BoundedContinuousFunction.ext
  intro t
  calc
    c y t = C t.val y := hcRead y (hUD hy) t
    _ = A₀ (t.val,y) := (hAgree t.val t.property y hy).symm
    _ = p y t := (hpRead y t).symm

run_cmd recordBoundary "EXACT_COEFFICIENT_PATHS_SMOOTH_FROM_LOCAL_EXTENSIONS"

private theorem inverseOfTwoSided {R : Type u} [MonoidWithZero R] {a b : R}
    (hab : a * b = 1) (hba : b * a = 1) : IsUnit a ∧ Ring.inverse a = b := by
  let unit : Rˣ := ⟨a,b,hab,hba⟩
  exact ⟨unit.isUnit,Ring.inverse_unit unit⟩

private theorem smoothInverseEndpoint {X : Type u} {F : Type v} {T : Type w}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [TopologicalSpace T]
    {V : BoundedContinuousFunction T F →L[ℝ]
      (BoundedContinuousFunction T F →L[ℝ] BoundedContinuousFunction T F)}
    {c : X → BoundedContinuousFunction T F} {x : X}
    (hc : ContDiffAt ℝ ∞ c x) (hu : IsUnit (1 - V (c x)))
    (start : BoundedContinuousFunction T F) (point : T) :
    ContDiffAt ℝ ∞ (fun y => Ring.inverse (1 - V (c y)) start point) x := by
  obtain ⟨unit,hunit⟩ := hu
  have hArg : ContDiffAt ℝ ∞ (fun y => 1 - V (c y)) x :=
    contDiffAt_const.sub (V.contDiff.contDiffAt.comp x hc)
  have hInv : ContDiffAt ℝ ∞ Ring.inverse (1 - V (c x)) := by
    rw [← hunit]
    exact contDiffAt_ringInverse ℝ unit
  have hApply : ContDiffAt ℝ ∞ (fun y => Ring.inverse (1 - V (c y)) start) x :=
    (hInv.comp x hArg).clm_apply contDiffAt_const
  exact (BoundedContinuousFunction.evalCLM ℝ point).contDiff.contDiffAt.comp x hApply

run_cmd recordBoundary "SMOOTH_INVERSE_AND_FIXED_PATH_EVALUATION"

set_option linter.style.haveILetI false in
theorem the_original_normal_connection_has_its_smooth_volterra_transport :
let E4 := S4StereographicMetric.E4;
let K := Matrix (Fin 2) (Fin 2) ℂ;
let OneForm := Fin 4 → E4 → K;
let z4 := fun x : E4 => (x 2 : ℂ) + (x 3 : ℂ) * Complex.I;
let scale := fun (s : ℝ) (x : E4) => (!₂[x 0,x 1,s * x 2,s * x 3] : E4);
let radial := fun (x : E4) => (!₂[0,0,x 2,x 3] : E4);
let read := fun (A : OneForm) (x v : E4) => ∑ i : Fin 4, v i • A i x;
let time := Set.Icc (0 : ℝ) 1;
let mid := Set.Ioo (0 : ℝ) 1;
letI : CompactSpace (↥time) :=
  isCompact_iff_compactSpace.mp (isCompact_Icc : IsCompact time);
let point := Set.projIcc (0 : ℝ) 1 zero_le_one;
let Path := BoundedContinuousFunction (↥time) K;
let End := Path →L[ℝ] Path;
let start := BoundedContinuousFunction.const (↥time) (1 : K);
∀ ε : ℝ, 0 < ε → ε < Real.pi / 2 →
  let D : Set E4 := {x | ‖z4 x‖ < ε};
  ∀ A : OneForm,
    (∀ i : Fin 4, ContDiffOn ℝ ∞ (A i) D) →
    (∀ (x : E4), x ∈ D → ∀ i : Fin 4,
      (A i x).conjTranspose = -(A i x) ∧ Matrix.trace (A i x) = 0) →
    let C := fun (s : ℝ) (x : E4) => -(read A (scale s x) (radial x));
    ∃ (V : Path →L[ℝ] End) (c : E4 → Path) (U : ℝ → E4 → K),
      (∀ (a f : Path) (t : ↥time),
        V a f t = ∫ s in 0..(t : ℝ), a (point s) * f (point s)) ∧
      ContDiffOn ℝ ∞ c D ∧
      (∀ x ∈ D, ∀ t : ↥time, c x t = C t.val x) ∧
      (∀ x ∈ D, IsUnit (1 - V (c x))) ∧
      (∀ (t : ℝ) (x : E4), U t x = Ring.inverse (1 - V (c x)) start (point t)) ∧
      (∀ x ∈ D, Continuous (fun t => U t x) ∧ U 0 x = 1 ∧
        ∀ t ∈ mid, HasDerivAt (fun s => U s x) (C t x * U t x) t) ∧
      ContDiffOn ℝ ∞ (fun x => U 1 x) D := by
  intro E4 K OneForm z4 scale radial read time mid
  let _ : CompactSpace (↥time) := timeCompact
  intro point Path End start ε hε hεlt D A hA hLie C
  have hCoefficient :=
    OriginalNormalConnectionHasItsLocallySmoothTimeCoefficient.the_original_normal_connection_has_its_locally_smooth_time_coefficient
      ε hε hεlt A hA hLie
  obtain ⟨c,hcSmooth,hcRead⟩ :=
    coefficientPaths (fun x hx => (hCoefficient.1 x hx).1) hCoefficient.2
  obtain ⟨V,_,hV,_,hInverse⟩ :=
    OriginalMatrixTransportHasItsVolterraInverse.original_matrix_transport_has_its_Volterra_inverse
  have hUnit (x : E4) : IsUnit (1 - V (c x)) := by
    obtain ⟨_,inv,_,hLeft,hRight,_⟩ := hInverse (c x)
    exact (inverseOfTwoSided hRight hLeft).1
  let U (t : ℝ) (x : E4) : K := Ring.inverse (1 - V (c x)) start (point t)
  refine ⟨V,c,U,hV,fun x hx => (hcSmooth x hx).contDiffWithinAt,hcRead,
    fun x _ => hUnit x,fun _ _ => rfl,?_,?_⟩
  · intro x hx
    obtain ⟨_,inv,_,hLeft,hRight,hMatrix⟩ := hInverse (c x)
    have hInv : Ring.inverse (1 - V (c x)) = inv := (inverseOfTwoSided hRight hLeft).2
    obtain ⟨hZero,_,hDeriv,_⟩ := hMatrix (1 : K)
    have hClip : Continuous point := continuous_projIcc
    refine ⟨?_,?_,?_⟩
    · change Continuous (fun t => Ring.inverse (1 - V (c x)) start (point t))
      rw [hInv]
      exact (inv start).continuous.comp hClip
    · simpa only [U,hInv] using hZero
    · intro t ht
      have hti : t ∈ time := ⟨ht.1.le,ht.2.le⟩
      have hPoint : (point t).val = t :=
        congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hti)
      have hValue : c x (point t) = C t x :=
        (hcRead x hx (point t)).trans (congrArg (fun s : ℝ => C s x) hPoint)
      change HasDerivAt (fun s => Ring.inverse (1 - V (c x)) start (point s))
        (C t x * Ring.inverse (1 - V (c x)) start (point t)) t
      rw [hInv,← hValue]
      exact hDeriv t ht
  · intro x hx
    exact (smoothInverseEndpoint (hcSmooth x hx) (hUnit x) start (point 1)).contDiffWithinAt

run_cmd recordBoundary "ORIGINAL_VOLTERRA_TRANSPORT_ASSEMBLED"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalNormalConnectionHasItsSmoothVolterraTransport
