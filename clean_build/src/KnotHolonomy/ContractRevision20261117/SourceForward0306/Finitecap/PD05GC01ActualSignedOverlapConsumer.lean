import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05CalibratedActualOverlap
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ProducedGlobalCalibratedCapAtlas
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
open GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "M" => ActualAuxiliaryDouble x d n hn
local notation "E" => (Fin 3 → ℝ) × ℝ
local notation "sgn" => actualDoubleGeneratorCalibration x d n hn

/-- Read the actual signed GC01 generator-transition law into the corrected
physical charts. The signs come from the native auxiliary double, including
the signed seam copy, not from chosen signs on a homology line. -/
theorem actual_double_corrected_overlap_positive
    (G : ActualDoubleGenerator x d n hn → OpenPartialHomeomorph (M) (E))
    (A : ChartedSpace (E) (M)) (laws : ProducedGeneratorOrientationLaws x d n hn G A)
    (i j : ActualDoubleGenerator x d n hn) (p : M)
    (he : p ∈ (G i).source) (hf : p ∈ (G j).source)
    (c k : OpenPartialHomeomorph (M) (E)) (hc : p ∈ c.source) (hk : p ∈ k.source)
    (u v : (E) → (E)) (hu : ∀ q, c q = u (G i q)) (hv : ∀ q, k q = v (G j q))
    (du : DifferentiableAt ℝ u (G i p)) (dv : DifferentiableAt ℝ v (G j p))
    (di : DifferentiableAt ℝ (actualRelativeChartOverlap (G i) (G j)) (G i p))
    (dk : DifferentiableAt ℝ (actualRelativeChartOverlap c k) (c p))
    (pu : 0 < (fderiv ℝ u (G i p)).det * sgn i (G i p))
    (pv : 0 < (fderiv ℝ v (G j p)).det * sgn j (G j p)) :
    0 < (fderiv ℝ (actualRelativeChartOverlap c k) (c p)).det := by
  apply calibrated_actual_overlap_positive (G i) (G j) c k p he hf hc hk u v hu hv du dv di dk
    (sgn i (G i p)) (sgn j (G j p)) (laws.2.1 i _) (laws.2.1 j _) pu pv
  have h := laws.2.2.2 i j (G i p)
    ⟨(G i).map_source he,by change (G i).symm (G i p) ∈ (G j).source; rw [(G i).left_inv he]; exact hf⟩
  change 0 < sgn j (G j p) * (fderiv ℝ (fun v : (E) => G j ((G i).symm v)) (G i p)).toLinearMap.det * sgn i (G i p)
  simpa only [(G i).left_inv he] using h

#print axioms actual_double_corrected_overlap_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
