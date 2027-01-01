import SC25CanonicalCollar

/-! The original seam-cube construction with its literal canonical
interior generators retained in the existential statement. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set CategoryTheory

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local instance : ChartedSpace PD06.Raw3 (GC01.actualBoundary x d n hn) :=
  GC01.actualBoundaryChartedSpace x d n hn

theorem canonical_trueSeamCube (p : GC01.actualBoundary x d n hn) :
    ∃ r : ℝ, 0 < r ∧
    ∃ f : C(PD04.V 3, GC01.actualBoundary x d n hn),
    ∃ G : C(PD04.V 4, SC01.Filled x d n),
      f 0 = p ∧
      (∀ y, chartAt PD06.Raw3 p (f y) = chartAt PD06.Raw3 p p + r • PD06.tanCube y) ∧
      (∀ y, G y = canonicalCollarFlow x d n hn
        ((f (PD06.tangentialProjection y)).val, PD06.inwardTime (canonicalCollarRadius x d n hn) y)) ∧
      (∀ y, G y ∈ GC01.actualBoundary x d n hn ↔
        PD06.inwardTime (canonicalCollarRadius x d n hn) y = 0) ∧
      (∀ y, y.ofLp 3 = -1 → G y = (f (PD06.tangentialProjection y)).val) ∧
      ∀ y, GC01.inclusion (GC01.actualBoundary x d n hn) true (G y) ∈
          (canonicalDoubleGenerators x d n hn (Sum.inr p)).source ∧
        canonicalDoubleGenerators x d n hn (Sum.inr p)
            (GC01.inclusion (GC01.actualBoundary x d n hn) true (G y)) =
          (chartAt PD06.Raw3 p p + r • PD06.tanCube (PD06.tangentialProjection y),
            PD06.inwardTime (canonicalCollarRadius x d n hn) y) := by
  let B := GC01.actualBoundary x d n hn
  let ε := canonicalCollarRadius x d n hn
  let γ := canonicalCollarFlow x d n hn
  let H := canonicalCollarHomeomorph x d n hn
  have he : 0 < ε := (canonicalCollarRadius_spec x d n hn).1
  have hH := (canonicalCollarHomeomorph_spec x d n hn).1
  have h0 := canonicalCollar_zero x d n hn
  have read := canonicalCollar_clock x d n hn
  obtain ⟨r, hr, f, f0, fs, fval⟩ :=
    PD06.boundedBoundaryCube (chartAt PD06.Raw3 p) p (mem_chart_source PD06.Raw3 p)
  let ymap : PD04.V 4 → B ×ˢ Ico 0 ε := fun y =>
    ⟨((f (PD06.tangentialProjection y)).val, PD06.inwardTime ε y),
      (f (PD06.tangentialProjection y)).property, PD06.inwardTime_window he y⟩
  have cy : Continuous ymap := by
    apply Continuous.subtype_mk
    apply Continuous.prodMk
    · exact continuous_subtype_val.comp (f.continuous.comp PD06.tangentialProjection.continuous)
    · change Continuous (fun y : PD04.V 4 => ε / 4 * (max (-1) (min 1 (y.ofLp 3)) + 1))
      exact ((continuous_const.max (continuous_const.min
        (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 3))).add_const 1).const_mul (ε / 4)
  let G : C(PD04.V 4, SC01.Filled x d n) :=
    ⟨fun y => (H (ymap y)).val, continuous_subtype_val.comp (H.continuous.comp cy)⟩
  have gval : ∀ y, G y = γ ((f (PD06.tangentialProjection y)).val, PD06.inwardTime ε y) :=
    fun y => hH (ymap y)
  have zero : ∀ y, PD06.inwardTime ε y = 0 → G y = (f (PD06.tangentialProjection y)).val := by
    intro y hz
    rw [gval, hz]
    exact h0 (f (PD06.tangentialProjection y))
  refine ⟨r, hr, f, G, f0, fval, gval, ?_, ?_, ?_⟩
  · intro y
    constructor
    · intro hb
      let b : B := ⟨G y,hb⟩
      let p0 : B ×ˢ Ico 0 ε := ⟨(b.val,0),b.property,le_rfl,he⟩
      have eq : H (ymap y) = H p0 := Subtype.ext ((hH p0).trans (h0 b)).symm
      exact congrArg (fun v : B ×ˢ Ico 0 ε => v.val.2) (H.injective eq)
    · intro hz
      rw [zero y hz]
      exact (f (PD06.tangentialProjection y)).property
  · intro y hy
    exact zero y (PD06.inwardTime_bottom ε hy)
  · intro y
    have R := read p (f (PD06.tangentialProjection y)) true (PD06.inwardTime ε y)
      (PD06.inwardTime_window he y)
    rw [gval]
    exact ⟨R.1.mpr (fs (PD06.tangentialProjection y)),
      R.2.trans (Prod.ext (fval (PD06.tangentialProjection y)) rfl)⟩

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
