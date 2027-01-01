import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01SignedFlowSmooth
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01CollarInverseFormula
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

/-- The inverse is proved smooth from the actual clock and signed trajectory
formula. Smoothness of the inverse is NOT an assumption or an inverse-theorem
API for halfspaces. Finite extensions are compared on actual positive tubes. -/
theorem collarInverse_smoothOn_of_clock_tube
    (v : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    {K : NNReal} (hv : LipschitzWith K v)
    (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)))
    (he : (e : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) = collarCoordinateFlow4 v hv)
    (C T : Set (EuclideanSpace ℝ (Fin 4))) (hT : T ⊆ e.target)
    (r : EuclideanSpace ℝ (Fin 4) → ℝ) (hr : ContDiffOn ℝ ∞ r T)
    (hclock : ∀ z ∈ T, r z = (e.symm z).ofLp 0)
    (hstay : ∀ z ∈ T, ∀ s ∈ Set.Icc (min 0 (-r z)) (max 0 (-r z)),
      ODE.globalSolution v hv z s ∈ C)
    (hext : ∀ N : ℕ, 1 ≤ N → ∃ w : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4),
      ∃ L : NNReal, ∃ hw : LipschitzWith L w,
        ContDiff ℝ (N : WithTop ℕ∞) w ∧ EqOn w v C) :
    ContDiffOn ℝ ∞ (e.symm : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) T := by
  let P : Set (EuclideanSpace ℝ (Fin 4) × ℝ) :=
    {a | ∀ s ∈ Set.Icc (min 0 a.2) (max 0 a.2), ODE.globalSolution v hv a.1 s ∈ C}
  have hs := fixedFlow_smoothOn_of_signed_compact_extensions v hv C P
    (fun a ha => ha) hext
  have hg : ContDiffOn ℝ ∞ (fun z => (z,-r z)) T := contDiffOn_id.prodMk hr.neg
  have hb := hs.comp hg (fun z hz => hstay z hz)
  have hform : ContDiffOn ℝ ∞
      (fun z => ODE.globalSolution v hv z (-r z) + r z • normalUnit4) T :=
    hb.add (hr.smul contDiffOn_const)
  apply hform.congr
  intro z hz
  exact collarLocalInverse_clock_formula v hv e he r z (hT hz) (hclock z hz)

#print axioms collarInverse_smoothOn_of_clock_tube
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
