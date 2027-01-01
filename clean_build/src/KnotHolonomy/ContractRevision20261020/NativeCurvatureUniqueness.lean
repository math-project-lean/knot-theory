import KnotHolonomy.ContractRevision20261020.NativeWeakCurvatureConstruction
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.VectorBundle.Pullback

/-! Genuine original smooth tests detect the native curvature pointwise.
The weak curvature identity detects the SAME alternating tensor almost
everywhere; no choice of a second physical curvature is hidden in this bridge. -/
noncomputable section
open Set Function Bundle Manifold MeasureTheory
open scoped Topology Manifold ContDiff BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000

namespace KnotHolonomy.ContractRevision20261020.NativeCurvatureUniqueness
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open NativeWeakCurvatureConstruction

universe u v w z

/-- Multiply the actual local bundle extension by a genuine smooth bump.
The resulting original global smooth section takes the prescribed fiber value. -/
theorem smoothSection_value_exists
    {P : Type v} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {H : Type w} [TopologicalSpace H] (I : ModelWithCorners ℝ P H)
    {M : Type z} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    [IsManifold I ∞ M]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (V : M → Type*) [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
    [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
    [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
    (x : M) (v₀ : V x) :
    ∃ s : ∀ y, V y,
      ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
        (fun y => (⟨y, s y⟩ : TotalSpace F V)) ∧ s x = v₀ := by
  obtain ⟨S, hS, hs⟩ := FiberBundle.exists_contMDiffOn_extend (k := ∞) I F v₀
  obtain ⟨U, hUS, hU, hxU⟩ := mem_nhds_iff.mp hS
  obtain ⟨ρ, _hρ, hρU⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.mp (hU.mem_nhds hxU)
  refine ⟨fun y => ρ y • FiberBundle.extend F v₀ y, ?_, ?_⟩
  · exact ρ.contMDiff.contMDiffOn.smul_section_of_tsupport hU hρU (hs.mono hUS)
  · simp only [SmoothBumpFunction.eq_one, FiberBundle.extend_apply_self, one_smul]

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G)

/-- The existing native smooth bundle restricted along the literal open inclusion. -/
def originalSmoothBundle :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  let f : ContMDiffMap (𝓡 4) (𝓡 4) (ASDGeometry.Complement G)
      (Completion.Ambient d) ∞ :=
    ⟨Subtype.val, contMDiff_subtype_val⟩
  exact ContMDiffVectorBundle.pullback SU2Model E.AmbientFiber (𝓡 4) f

theorem smoothOriginalSection_value_exists (q : ASDGeometry.Complement G) (s₀ : E.Fiber q) :
    ∃ s : OriginalSection E, SmoothOriginalSection E s ∧ s q = s₀ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := originalSmoothBundle E
  exact smoothSection_value_exists (𝓡 4) SU2Model E.Fiber q s₀

theorem smoothVectorField_value_exists (q : ASDGeometry.Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ v₀ : TangentSpace (𝓡 4) q,
    ∃ X : ASDConfiguration.VectorField (G := G),
      ASDConfiguration.SmoothVectorField X ∧ X q = v₀ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro v₀
  exact smoothSection_value_exists (𝓡 4) (Model 4) (TangentSpace (𝓡 4)) q v₀

theorem fin_two_eta {T : Type*} (v : Fin 2 → T) : ![v 0, v 1] = v := by
  funext i
  fin_cases i <;> rfl

/-- Every actual Cartan representation is determined by the original connection. -/
theorem curvatureRepresents_unique (A : E.NativeConnection) (F H : ASDClosedGraph.TwoForm E)
    (hF : ASDClosedGraph.CurvatureRepresents E A F)
    (hH : ASDClosedGraph.CurvatureRepresents E A H) : F = H := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  funext q
  apply ContinuousAlternatingMap.ext
  intro v
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro s₀
  obtain ⟨X, hX, hXq⟩ := smoothVectorField_value_exists (G := G) q (v 0)
  obtain ⟨Y, hY, hYq⟩ := smoothVectorField_value_exists (G := G) q (v 1)
  obtain ⟨s, hs, hsq⟩ := smoothOriginalSection_value_exists E q s₀
  have h := (hF X Y s hX hY hs q).symm.trans (hH X Y s hX hY hs q)
  rw [hXq, hYq, hsq, fin_two_eta] at h
  exact h

local instance : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)

/-- The original endomorphism-action equation is exactly equality to the
single constructed alternating weak curvature, almost everywhere. -/
theorem weakCurvatureIdentity_iff_ae_eq (μ : ASDGeometry.VolumeMeasure G)
    (a : ASDAdjoint.CovariantTensor E 1) (da : ASDAdjoint.CovariantTensor E 2)
    (Fref F : ASDClosedGraph.TwoForm E) :
    ASDClosedGraph.WeakCurvatureIdentity E μ a da Fref F ↔
      ∀ᵐ q ∂μ, F q = actualWeakCurvature E a da Fref q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  have hactual := actualWeakCurvature_identity E μ a da Fref
  constructor
  · intro hF
    filter_upwards [hF, hactual] with q hq haq
    apply ContinuousAlternatingMap.ext
    intro v
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro s
    have h := (hq (v 0) (v 1) s).trans (haq (v 0) (v 1) s).symm
    rw [fin_two_eta] at h
    exact h
  · intro hF
    filter_upwards [hF, hactual] with q hq haq
    rw [hq]
    exact haq

theorem weakCurvatureIdentity_ae_unique (μ : ASDGeometry.VolumeMeasure G)
    (a : ASDAdjoint.CovariantTensor E 1) (da : ASDAdjoint.CovariantTensor E 2)
    (Fref F H : ASDClosedGraph.TwoForm E)
    (hF : ASDClosedGraph.WeakCurvatureIdentity E μ a da Fref F)
    (hH : ASDClosedGraph.WeakCurvatureIdentity E μ a da Fref H) :
    ∀ᵐ q ∂μ, F q = H q := by
  filter_upwards [(weakCurvatureIdentity_iff_ae_eq E μ a da Fref F).mp hF,
    (weakCurvatureIdentity_iff_ae_eq E μ a da Fref H).mp hH] with q hqF hqH
  exact hqF.trans hqH.symm

theorem weakCurvatureIdentity_congr (μ : ASDGeometry.VolumeMeasure G)
    (a : ASDAdjoint.CovariantTensor E 1) (da : ASDAdjoint.CovariantTensor E 2)
    (Fref F H : ASDClosedGraph.TwoForm E) (hFH : ∀ᵐ q ∂μ, F q = H q) :
    ASDClosedGraph.WeakCurvatureIdentity E μ a da Fref F ↔
      ASDClosedGraph.WeakCurvatureIdentity E μ a da Fref H := by
  rw [weakCurvatureIdentity_iff_ae_eq, weakCurvatureIdentity_iff_ae_eq]
  constructor
  · intro h
    filter_upwards [hFH, h] with q hq hqF
    exact hq.symm.trans hqF
  · intro h
    filter_upwards [hFH, h] with q hq hqH
    exact hq.trans hqH

#print axioms smoothOriginalSection_value_exists
#print axioms curvatureRepresents_unique
#print axioms weakCurvatureIdentity_iff_ae_eq

end KnotHolonomy.ContractRevision20261020.NativeCurvatureUniqueness
