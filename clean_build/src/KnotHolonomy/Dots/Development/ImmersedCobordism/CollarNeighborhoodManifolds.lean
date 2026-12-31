import KnotHolonomy.Dots.Development.ImmersedCobordism.SmoothCollarMaps

/-! # The collar neighborhoods retain the actual open-submanifold structures -/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

def outerShellOpen (d : ImmersedDisk K) : TopologicalSpace.Opens (PuncturedSpace d) :=
  ⟨outerShellNeighborhood d, outerShellNeighborhood_isOpen d⟩
def innerShellOpen (d : ImmersedDisk K) : TopologicalSpace.Opens (PuncturedSpace d) :=
  ⟨innerShellNeighborhood d, innerShellNeighborhood_isOpen d⟩
def outerSourceOpen (d : ImmersedDisk K) : TopologicalSpace.Opens (PuncturedSource d) :=
  ⟨outerSourceNeighborhood d, outerSourceNeighborhood_isOpen d⟩
def innerSourceOpen (d : ImmersedDisk K) : TopologicalSpace.Opens (PuncturedSource d) :=
  ⟨innerSourceNeighborhood d, innerSourceNeighborhood_isOpen d⟩

instance outerShellNeighborhood_chartedSpace (d : ImmersedDisk K) :
    ChartedSpace (EuclideanHalfSpace 4) (outerShellNeighborhood d) :=
  inferInstanceAs (ChartedSpace (EuclideanHalfSpace 4) (outerShellOpen d))
instance innerShellNeighborhood_chartedSpace (d : ImmersedDisk K) :
    ChartedSpace (EuclideanHalfSpace 4) (innerShellNeighborhood d) :=
  inferInstanceAs (ChartedSpace (EuclideanHalfSpace 4) (innerShellOpen d))
instance outerSourceNeighborhood_chartedSpace (d : ImmersedDisk K) :
    ChartedSpace (EuclideanHalfSpace 2) (outerSourceNeighborhood d) :=
  inferInstanceAs (ChartedSpace (EuclideanHalfSpace 2) (outerSourceOpen d))
instance innerSourceNeighborhood_chartedSpace (d : ImmersedDisk K) :
    ChartedSpace (EuclideanHalfSpace 2) (innerSourceNeighborhood d) :=
  inferInstanceAs (ChartedSpace (EuclideanHalfSpace 2) (innerSourceOpen d))

instance outerShellNeighborhood_isManifold (d : ImmersedDisk K) :
    IsManifold (𝓡∂ 4) ∞ (outerShellNeighborhood d) :=
  inferInstanceAs (IsManifold (𝓡∂ 4) ∞ (outerShellOpen d))
instance innerShellNeighborhood_isManifold (d : ImmersedDisk K) :
    IsManifold (𝓡∂ 4) ∞ (innerShellNeighborhood d) :=
  inferInstanceAs (IsManifold (𝓡∂ 4) ∞ (innerShellOpen d))
instance outerSourceNeighborhood_isManifold (d : ImmersedDisk K) :
    IsManifold (𝓡∂ 2) ∞ (outerSourceNeighborhood d) :=
  inferInstanceAs (IsManifold (𝓡∂ 2) ∞ (outerSourceOpen d))
instance innerSourceNeighborhood_isManifold (d : ImmersedDisk K) :
    IsManifold (𝓡∂ 2) ∞ (innerSourceNeighborhood d) :=
  inferInstanceAs (IsManifold (𝓡∂ 2) ∞ (innerSourceOpen d))

theorem outerShellNeighborhood_value_smooth (d : ImmersedDisk K) :
    ContMDiff (𝓡∂ 4) 𝓘(ℝ, E4) ∞ (fun y : outerShellNeighborhood d => (y.val : E4)) :=
  (puncturedSpace_inclusion_immersion d).contMDiff.comp (contMDiff_subtype_val (U := outerShellOpen d))
theorem innerShellNeighborhood_value_smooth (d : ImmersedDisk K) :
    ContMDiff (𝓡∂ 4) 𝓘(ℝ, E4) ∞ (fun y : innerShellNeighborhood d => (y.val : E4)) :=
  (puncturedSpace_inclusion_immersion d).contMDiff.comp (contMDiff_subtype_val (U := innerShellOpen d))
theorem outerSourceNeighborhood_value_smooth (d : ImmersedDisk K) :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, E2) ∞ (fun x : outerSourceNeighborhood d => (x.val : E2)) :=
  (puncturedSource_inclusion_smooth d).comp (contMDiff_subtype_val (U := outerSourceOpen d))
theorem innerSourceNeighborhood_value_smooth (d : ImmersedDisk K) :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, E2) ∞ (fun x : innerSourceNeighborhood d => (x.val : E2)) :=
  (puncturedSource_inclusion_smooth d).comp (contMDiff_subtype_val (U := innerSourceOpen d))

theorem outerShellCollarHomeomorph_smooth (d : ImmersedDisk K) :
    ContMDiff sphereCollarModel (𝓡∂ 4) ∞ (outerShellCollarHomeomorph d) :=
  (ContMDiff.subtypeVal_comp_iff (outerShellOpen d) _).mp (outerShellCollar_smooth d)
theorem innerShellCollarHomeomorph_smooth (d : ImmersedDisk K) :
    ContMDiff sphereCollarModel (𝓡∂ 4) ∞ (innerShellCollarHomeomorph d) :=
  (ContMDiff.subtypeVal_comp_iff (innerShellOpen d) _).mp (innerShellCollar_smooth d)
theorem outerSourceCollarHomeomorph_smooth (d : ImmersedDisk K) :
    ContMDiff sourceCollarModel (𝓡∂ 2) ∞ (outerSourceCollarHomeomorph d) :=
  (ContMDiff.subtypeVal_comp_iff (outerSourceOpen d) _).mp (outerSourceCollar_smooth d)
theorem innerSourceCollarHomeomorph_smooth (d : ImmersedDisk K) :
    ContMDiff sourceCollarModel (𝓡∂ 2) ∞ (innerSourceCollarHomeomorph d) :=
  (ContMDiff.subtypeVal_comp_iff (innerSourceOpen d) _).mp (innerSourceCollar_smooth d)

section NormNormalization
variable {E A H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [TopologicalSpace H]
  {I : ModelWithCorners ℝ A H} [TopologicalSpace M] [ChartedSpace H M]

/-- The actual norm is smooth along any smooth map avoiding zero. -/
theorem contMDiff_norm_of_ne_zero {f : M → E} (hf : ContMDiff I 𝓘(ℝ, E) ∞ f)
    (hn : ∀ x, f x ≠ 0) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => ‖f x‖) := by
  intro x
  exact (contDiffAt_norm ℝ (hn x)).comp_contMDiffAt (hf x)

/-- Actual radial normalization is smooth on its proved nonzero domain. -/
theorem contMDiff_normalize_of_ne_zero {f : M → E} (hf : ContMDiff I 𝓘(ℝ, E) ∞ f)
    (hn : ∀ x, f x ≠ 0) : ContMDiff I 𝓘(ℝ, E) ∞ (fun x => ‖f x‖⁻¹ • f x) :=
  ((contMDiff_norm_of_ne_zero hf hn).inv₀ (fun x => norm_ne_zero_iff.mpr (hn x))).smul hf

end NormNormalization
end KnotHolonomy.Dots.Development.ImmersedCobordism
