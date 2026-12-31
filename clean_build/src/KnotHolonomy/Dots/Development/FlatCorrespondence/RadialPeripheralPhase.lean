import KnotHolonomy.Dots.Development.FlatCorrespondence.PeripheralTorusLoops
import KnotHolonomy.Dots.Development.FlatCorrespondence.PeripheralPhaseSmooth

/-! Genuine smooth longitude phase on the actual complement's geometric
radial torus. Its commutation is proved from actual topology; only the exact
noncentral diagonal meridian image remains an explicit peripheral input. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Manifold
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Family
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

variable (K : Representative) (b : Complement K)
  (r : ℝ) (hr : 0 < r) (hrR : r < tubeRadius K)
  (η : Path.Homotopic.Quotient b (radialTubePoint K r hr hrR (1, 1)))
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H' : Type*} [TopologicalSpace H'] (I : ModelWithCorners ℝ E H')
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I ∞ M]
  (ρ : M → (FundamentalGroup (Complement K) b →* SU2))
  (θ : M → ℝ) (hθ : ∀ x, Real.sin (θ x) ≠ 0)
  (hμ : ∀ x, ρ x (radialPeripheralHom K b r hr hrR η peripheralMeridianTorusClass) =
    SU2Characters.meridian (θ x))
  (hs : ∀ γ, ContMDiff I 𝓘(ℝ, Matrix2) ∞ (fun x => (ρ x γ : Matrix2)))

include hμ in
/-- Actual geometric commutation supplies the precise full-group centralizer
equation at every parameter; it is not an additional algebraic certificate. -/
theorem radialLongitude_commutes_meridian (x : M) :
    Commute (ρ x (radialPeripheralHom K b r hr hrR η peripheralLongitudeTorusClass))
      (SU2Characters.meridian (θ x)) := by
  have h := (radialPeripheralClasses_commute K b r hr hrR η).map (ρ x)
  rwa [hμ x] at h

/-- The actual full-SU2 longitude phase at each genuine parameter. -/
def radialLongitudePhase (x : M) : Circle :=
  peripheralDiagonalPhase (ρ x (radialPeripheralHom K b r hr hrR η peripheralLongitudeTorusClass))
    (θ x) (hθ x) (radialLongitude_commutes_meridian K b r hr hrR η ρ θ hμ x)

include hs in
/-- Genuine native smoothness of the actual geometric longitude phase. -/
theorem radialLongitudePhase_contMDiff :
    ContMDiff I (𝓡 1) ∞ (radialLongitudePhase K b r hr hrR η ρ θ hθ hμ) :=
  peripheralDiagonalPhase_contMDiff I
    (fun x => ρ x (radialPeripheralHom K b r hr hrR η peripheralLongitudeTorusClass)) θ hθ
    (radialLongitude_commutes_meridian K b r hr hrR η ρ θ hμ)
    (hs (radialPeripheralHom K b r hr hrR η peripheralLongitudeTorusClass))

/-- The actual matrix, including its SU2 central value, is exactly recovered. -/
theorem radialLongitudePhase_recovers (x : M) :
    circleDiagonal (radialLongitudePhase K b r hr hrR η ρ θ hθ hμ x) =
      ρ x (radialPeripheralHom K b r hr hrR η peripheralLongitudeTorusClass) :=
  peripheralDiagonalPhase_recovers _ _ _ _

include hs hθ hμ in
/-- Around each actual parameter, the true longitude image admits a smooth
real angle. No zero value, preferred framing or global logarithm is asserted. -/
theorem exists_radialLongitudeAngle (a : M) :
    ∃ V : Set M, IsOpen V ∧ a ∈ V ∧ ∃ α : M → ℝ,
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ α V ∧
      ∀ x, SU2Characters.meridian (α x) =
        ρ x (radialPeripheralHom K b r hr hrR η peripheralLongitudeTorusClass) := by
  obtain ⟨V, hV, ha, hα⟩ := exists_peripheralLongitudeAngle_smooth_neighborhood I
    (fun x => ρ x (radialPeripheralHom K b r hr hrR η peripheralLongitudeTorusClass)) θ hθ
    (radialLongitude_commutes_meridian K b r hr hrR η ρ θ hμ)
    (hs (radialPeripheralHom K b r hr hrR η peripheralLongitudeTorusClass)) a
  refine ⟨V, hV, ha, _, hα, ?_⟩
  intro x
  exact peripheralLongitudeAngle_recovers _ _ _ _ a x

end KnotHolonomy.Dots.Development.FlatCorrespondence
