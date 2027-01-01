import DR01ActualBoundaryHomotopy
import DR01CylinderDomain

noncomputable section
set_option autoImplicit false

open Set Function Filter Manifold Topology
open scoped ContDiff Manifold Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DR01

open GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceActualCapInteriorModel

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

local notation "F" => CapFilledCarrier x d n
local notation "B" => actualBoundary x d n hn
local notation "IF" => modelWithCornersEuclideanHalfSpace 4
local notation "IB" => 𝓘(ℝ, Fin 3 → ℝ)

/-- The time and tangential derivative of the actual homotopy factors
through the SAME original boundary inclusion. Unique derivatives are used
only on the source time cylinder in its own manifold model. -/
theorem actualLocalBoundaryHomotopy_derivative_factorization
    (V : TopologicalSpace.Opens F) (f : ℝ × V → F) (b : V) (hb : b.val ∈ B)
    (hm : MapsTo f (Icc (0 : ℝ) 1 ×ˢ (univ : Set V)) V)
    (hface : MapsTo (fun q : ℝ × actualOpenBoundary x d n hn V =>
        f (q.1, localBoundaryInclusion x d n hn V q.2))
      (Icc (0 : ℝ) 1 ×ˢ (univ : Set (actualOpenBoundary x d n hn V))) B) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    letI := actualBoundaryChartedSpace x d n hn
    let j := localBoundaryInclusion x d n hn V
    let P := openLift V f b
    let Q := actualLocalBoundaryHomotopy x d n hn V f b hb
    ContMDiffOn (𝓘(ℝ, ℝ).prod IF) IF ∞ f (Icc (0 : ℝ) 1 ×ˢ (univ : Set V)) →
    ∀ q : ℝ × actualOpenBoundary x d n hn V, q.1 ∈ Icc (0 : ℝ) 1 →
      (mfderivWithin (𝓘(ℝ, ℝ).prod IF) IF P
          (Icc (0 : ℝ) 1 ×ˢ (univ : Set V)) (q.1, j q.2)).comp
        ((ContinuousLinearMap.id ℝ ℝ).prodMap (mfderiv IB IF j q.2)) =
      (mfderiv IB IF j (Q q)).comp
        (mfderivWithin (𝓘(ℝ, ℝ).prod IB) IB Q
          (Icc (0 : ℝ) 1 ×ˢ (univ : Set (actualOpenBoundary x d n hn V))) q) := by
  let := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  let := actualBoundaryChartedSpace x d n hn
  let BV := actualOpenBoundary x d n hn V
  let j := localBoundaryInclusion x d n hn V
  let P := openLift V f b
  let Q := actualLocalBoundaryHomotopy x d n hn V f b hb
  let pre := fun q : ℝ × BV => (q.1, j q.2)
  let C := Icc (0 : ℝ) 1 ×ˢ (univ : Set V)
  let CΓ := Icc (0 : ℝ) 1 ×ˢ (univ : Set BV)
  dsimp only
  intro hf q hq
  have hj : ContMDiff IB IF ∞ j := localBoundaryInclusion_smooth x d n hn V
  have hP : ContMDiffOn (𝓘(ℝ, ℝ).prod IF) IF ∞ P C :=
    openLift_contMDiffOn IF (𝓘(ℝ, ℝ).prod IF) V f b C hm hf
  have hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod IB) IB ∞ Q CΓ :=
    actualLocalBoundaryHomotopy_contMDiffOn x d n hn V f b hb hm hface hf
  have hpre : ContMDiff (𝓘(ℝ, ℝ).prod IB) (𝓘(ℝ, ℝ).prod IF) ∞ pre :=
    contMDiff_id.prodMap hj
  have hpreMap : MapsTo pre CΓ C := fun _ hz => ⟨hz.1, mem_univ _⟩
  have hqC : q ∈ CΓ := ⟨hq, mem_univ _⟩
  have hu := timeCylinder_uniqueMDiffWithinAt IB q hq
  have hpreD := hpre.mdifferentiableAt (by simp) (x := q)
  have hjD := hj.mdifferentiableAt (by simp) (x := q.2)
  have hprod : mfderivWithin (𝓘(ℝ, ℝ).prod IB) (𝓘(ℝ, ℝ).prod IF) pre CΓ q =
      (ContinuousLinearMap.id ℝ ℝ).prodMap (mfderiv IB IF j q.2) := by
    rw [mfderivWithin_eq_mfderiv hu hpreD]
    change mfderiv (𝓘(ℝ, ℝ).prod IB) (𝓘(ℝ, ℝ).prod IF) (Prod.map id j) q = _
    rw [mfderiv_prodMap mdifferentiableAt_id hjD, mfderiv_id]
    ext v <;> rfl
  have left := mfderivWithin_comp q
    ((hP (pre q) (hpreMap hqC)).mdifferentiableWithinAt (by simp))
    hpreD.mdifferentiableWithinAt hpreMap hu
  rw [hprod] at left
  have right := mfderivWithin_comp (f := Q) (g := j) (u := univ) q
    ((hj (Q q)).mdifferentiableAt (by simp)).mdifferentiableWithinAt
    ((hQ q hqC).mdifferentiableWithinAt (by simp)) (mapsTo_univ Q CΓ) hu
  rw [mfderivWithin_univ] at right
  have hsquare (z : ℝ × BV) (hz : z ∈ CΓ) : j (Q z) = P (pre z) :=
    actualLocalBoundaryHomotopy_square x d n hn V f b hb hm hface z hz.1
  have heq : mfderivWithin (𝓘(ℝ, ℝ).prod IB) IF (j ∘ Q) CΓ q =
      mfderivWithin (𝓘(ℝ, ℝ).prod IB) IF (P ∘ pre) CΓ q := by
    have h := mfderivWithin_congr (I := 𝓘(ℝ, ℝ).prod IB) (I' := IF)
      (f := P ∘ pre) (f₁ := j ∘ Q) (s := CΓ) (x := q)
      (fun z hz => hsquare z hz) (hsquare q hqC)
    ext v
    exact congrArg (fun D => D v) h
  exact left.symm.trans (heq.symm.trans right)

#print axioms actualLocalBoundaryHomotopy_derivative_factorization

end KnotHolonomy.ContractRevision20261117.SourceForward0306.DR01
