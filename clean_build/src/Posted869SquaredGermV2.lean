import Actual868PhysicalSmooth
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeNormalCoverMetricRegularity
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open GC03 GC04 GC05 GC06 Geometry.GG02 Geometry.Native782
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (p : Completion.Surface d.disk)
local notation "g₈" => actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p)
variable (e : Coord 4 ≃L[ℝ] Model 4)
local notation "T₈" => fun q => tensorMatrix (originalTensor x d S p e q)



/-- Historical chart coordinates are not assumed to be the registered coordinates.
This receiver uses the ACTUAL same full-domain cost for every point of the chosen box. -/
noncomputable def posted869Squared {U : Type*} (pos : U → Model 4) (D : U → U → ENNReal)
    (q : U) (w : Coord 4) : ℝ := by
  classical
  exact if h : e w ∈ range pos then (D q (Classical.choose h)).toReal^2 else 0

theorem posted869_squared_germ {U : Type*} (pos : U → Model 4) (openPos : IsOpen (range pos))
    (D : U → U → ENNReal)
    (cmp : ∀ q z, ambientIntrinsic 𝓘(ℝ,Model 4) g₈ (range pos) (pos q) (pos z) = D q z)
    (hS : S.GeometryConditions) (K : Set (Coord 4)) (hK : IsCompact K)
    (inside : K ⊆ e ⁻¹' (range pos)) :
    ∃ r > 0, ∀ q : U, e.symm (pos q) ∈ K →
      ∀ w ∈ e ⁻¹' (range pos), dist w (e.symm (pos q)) < r →
        ContDiffAt ℝ ∞ (posted869Squared e pos D q) w ∧ ∀ v : Coord 4, v ≠ 0 →
          0 < fderiv ℝ (fderiv ℝ (posted869Squared e pos D q)) w v v := by
  classical
  let O := e ⁻¹' (range pos)
  have oo : IsOpen O := openPos.preimage e.continuous
  have im : e '' O = range pos := by
    ext z
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact hy
    · intro hz
      exact ⟨e.symm z,by simpa [O] using hz,e.apply_symm_apply _⟩
  obtain ⟨r,hr,sm⟩ := source868_actual_relative_squared_smooth x d S p e hS K O hK inside oo
  refine ⟨r,hr,?_⟩
  intro q hq w hw hdist
  have h := sm (e.symm (pos q)) hq w hdist
  simp only [im,e.apply_symm_apply] at h
  let f := fun y : Coord 4 => (ambientIntrinsic 𝓘(ℝ,Model 4) g₈ (range pos) (pos q) (e y)).toReal^2
  have agree : posted869Squared e pos D q =ᶠ[𝓝 w] f := by
    filter_upwards [oo.mem_nhds hw] with z hz
    have hmem : e z ∈ range pos := hz
    simp only [posted869Squared,dite_eq_left hmem,f]
    rw [← cmp q (Classical.choose hmem),Classical.choose_spec hmem]
  refine ⟨h.1.congr_of_eventuallyEq agree,?_⟩
  intro v hv
  rw [agree.fderiv.fderiv_eq]
  exact h.2 v hv
#print axioms posted869_squared_germ
end KnotHolonomy.ContractRevision20261117.SourceForward0306
