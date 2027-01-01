import Joint1102GC12SameCoverGC10

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold Topology
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC12
open GC03 GC06
variable {m : ℕ} {g : MetricCoeff m} {O K : Set (Coord m)}

/-- Prefix length is taken in the literal, unchanged original path ball. -/
theorem originalVisitedFits1104 (gu : ∀ x ∈ O, ∀ i j, ContinuousAt (fun y => g y i j) x)
    {z₀ u : Coord m} {r ℓ : ℝ} (small : ℓ < r) (fit : pathBall g O z₀ r ⊆ K) :
    ∀ z, Visits g O z₀ u z ℓ → z ∈ K := by
  intro z visited
  obtain ⟨j,k,e,hpref,htail⟩ := visits_split gu visited
  have h := length_nonneg htail
  exact fit ⟨j,by linarith,hpref⟩

private theorem originalSpeedContinuous1104
    (gu : ∀ x ∈ O, ∀ i j, ContinuousAt (fun y => g y i j) x)
    (X : ℝ → Coord m) {a b : ℝ}
    (reg : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 X t) (inside : MapsTo X (Icc a b) O) :
    ContinuousOn (fun t => Real.sqrt (metricSquare g (X t) (deriv X t))) (Icc a b) := by
  intro t ht
  have dx := continuous_derivative_at (reg t ht)
  have gx (i j : Fin m) := (gu _ (inside ht) i j).comp (reg t ht).continuousAt
  have ev (i : Fin m) : ContinuousAt (fun s => deriv X s i) t := (continuous_apply i).continuousAt.comp dx
  apply ContinuousAt.continuousWithinAt
  apply ContinuousAt.sqrt
  apply point_sum; intro i _
  apply point_sum; intro j _
  exact ((ev i).mul (gx i j)).mul (ev j)

/-- Internal composition of a true segment/join witness: each new segment is
the very same parameter interval after applying Q. The local square inequality
will be supplied by the original product-collar metric, not a SOURCE input. -/
theorem originalProjectedPiecewise1104
    (gu : ∀ x ∈ O, ∀ i j, ContinuousAt (fun y => g y i j) x)
    (Q : Coord m → Coord m) (qm : MapsTo Q K O) (qs : ∀ z ∈ K, ContDiffAt ℝ ∞ Q z)
    (sq : ∀ z ∈ K, ∀ w : Coord m, metricSquare g (Q z) (fderiv ℝ Q z w) ≤ metricSquare g z w)
    {x y : Coord m} {ℓ : ℝ} (v : PiecewiseLength g O x y ℓ) :
    (∀ z, Visits g O x y z ℓ → z ∈ K) →
    ∃ ℓ', ℓ' ≤ ℓ ∧ PiecewiseLength g O (Q x) (Q y) ℓ' := by
  induction v with
  | seg X a b hab reg inside =>
    intro all
    have mem (t : ℝ) (ht : t ∈ Icc a b) : X t ∈ K :=
      all _ (Visits.seg X a b t ht reg inside)
    have mA : MapsTo (Q ∘ X) (Icc a b) O := fun _ ht => qm (mem _ ht)
    have rg (t : ℝ) (ht : t ∈ Icc a b) : ContDiffAt ℝ 1 (Q ∘ X) t :=
      ((qs _ (mem t ht)).of_le (by simp)).comp t (reg t ht)
    have bd (t : ℝ) (ht : t ∈ Icc a b) :
        Real.sqrt (metricSquare g ((Q ∘ X) t) (deriv (Q ∘ X) t)) ≤
          Real.sqrt (metricSquare g (X t) (deriv X t)) := by
      have hd := ((qs _ (mem t ht)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
        ((reg t ht).differentiableAt (by simp)).hasDerivAt
      rw [hd.deriv]
      exact Real.sqrt_le_sqrt (sq _ (mem t ht) _)
    refine ⟨pathLength g (Q ∘ X) a b,?_,PiecewiseLength.seg (Q ∘ X) a b hab rg mA⟩
    exact intervalIntegral.integral_mono_on hab
      ((originalSpeedContinuous1104 gu (Q ∘ X) rg mA).intervalIntegrable_of_Icc hab)
      ((originalSpeedContinuous1104 gu X reg inside).intervalIntegrable_of_Icc hab) bd
  | join vl vr il ir =>
    intro all
    obtain ⟨l,hl,L⟩ := il (fun w visit => all w (Visits.left visit vr))
    obtain ⟨k,hk,R⟩ := ir (fun w visit => all w (Visits.right vl visit))
    exact ⟨l+k,add_le_add hl hk,PiecewiseLength.join L R⟩

#print axioms originalVisitedFits1104
#print axioms originalProjectedPiecewise1104
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC12
