import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeMetricAlgebra

/-!
Intrinsic metric compatibility and Koszul identity for the ORIGINAL
leviCivitaFormula. The inputs are the original smooth metric and actual local
smoothness of the same vector fields; no independent connection is supplied.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]
  (g : SmoothMetric (n := n) M)

theorem nativeLeviCivita_coordinate_vector (q : M)
    (Y X : VectorField (n := n) (M := M)) :
    tangentCoordinates q (leviCivitaFormula g Y X q) =
      fderiv ℝ (chartVector q Y) ((extChartAt (𝓡 n) q) q)
        (chartVector q X ((extChartAt (𝓡 n) q) q)) +
      nativeChartChristoffelVector g q ((extChartAt (𝓡 n) q) q)
        (chartVector q X ((extChartAt (𝓡 n) q) q))
        (chartVector q Y ((extChartAt (𝓡 n) q) q)) := by
  apply PiLp.ext
  intro out
  rw [PiLp.add_apply, nativeLeviCivita_coordinate_component]
  rfl

theorem nativeMetricPair_nativeChartBilinear (q : M)
    (X Y : VectorField (n := n) (M := M)) :
    g.tensor q (X q) (Y q) =
      nativeChartMetricBilinear g q ((extChartAt (𝓡 n) q) q)
        (chartVector q X ((extChartAt (𝓡 n) q) q))
        (chartVector q Y ((extChartAt (𝓡 n) q) q)) := by
  simpa only [nativeChartMetricBilinear, chartVector_at_center] using
    nativeMetricPair_at_center g q X Y

theorem nativeMetricPair_directional_expansion (q : M)
    (X Y Z : VectorField (n := n) (M := M))
    (hY : ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n)) ∞
      (fun x => (⟨x, Y x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n)))) q)
    (hZ : ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n)) ∞
      (fun x => (⟨x, Z x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n)))) q) :
    mvfderiv (𝓡 n) (fun x => g.tensor x (Y x) (Z x)) q (X q) =
      nativeChartMetricDirectional g q ((extChartAt (𝓡 n) q) q)
        (chartVector q X ((extChartAt (𝓡 n) q) q))
        (chartVector q Y ((extChartAt (𝓡 n) q) q))
        (chartVector q Z ((extChartAt (𝓡 n) q) q)) +
      nativeChartMetricBilinear g q ((extChartAt (𝓡 n) q) q)
        (fderiv ℝ (chartVector q Y) ((extChartAt (𝓡 n) q) q)
          (chartVector q X ((extChartAt (𝓡 n) q) q)))
        (chartVector q Z ((extChartAt (𝓡 n) q) q)) +
      nativeChartMetricBilinear g q ((extChartAt (𝓡 n) q) q)
        (chartVector q Y ((extChartAt (𝓡 n) q) q))
        (fderiv ℝ (chartVector q Z) ((extChartAt (𝓡 n) q) q)
          (chartVector q X ((extChartAt (𝓡 n) q) q))) := by
  have hbase : (extChartAt (𝓡 n) q).symm ((extChartAt (𝓡 n) q) q) = q :=
    extChartAt_to_inv (I := 𝓡 n) q
  have hY' : ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n)) ∞
      (fun x => (⟨x, Y x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n))))
      ((extChartAt (𝓡 n) q).symm ((extChartAt (𝓡 n) q) q)) := by
    rw [hbase]
    exact hY
  have hZ' : ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n)) ∞
      (fun x => (⟨x, Z x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n))))
      ((extChartAt (𝓡 n) q).symm ((extChartAt (𝓡 n) q) q)) := by
    rw [hbase]
    exact hZ
  rw [nativeMetricPair_directionalDerivative g q X Y Z hY hZ,
    nativeMetricPair_coordinate_fderiv g q Y Z _ _ (mem_extChartAt_target q) hY' hZ']
  simp only [nativeChartMetricDirectional, nativeChartMetricBilinear,
    Finset.sum_add_distrib]

/-- Intrinsic metric compatibility of the original varying-chart formula,
deduced from the literal derivative and finite coefficient identities. -/
theorem nativeLeviCivita_metricCompatibility (q : M)
    (X Y Z : VectorField (n := n) (M := M))
    (hY : ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n)) ∞
      (fun x => (⟨x, Y x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n)))) q)
    (hZ : ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n)) ∞
      (fun x => (⟨x, Z x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n)))) q) :
    mvfderiv (𝓡 n) (fun x => g.tensor x (Y x) (Z x)) q (X q) =
      g.tensor q (leviCivitaFormula g Y X q) (Z q) +
        g.tensor q (Y q) (leviCivitaFormula g Z X q) := by
  have hΓ := nativeChartChristoffel_metricCompatibility g q ((extChartAt (𝓡 n) q) q)
    (chartVector q X ((extChartAt (𝓡 n) q) q))
    (chartVector q Y ((extChartAt (𝓡 n) q) q))
    (chartVector q Z ((extChartAt (𝓡 n) q) q)) (mem_extChartAt_target q)
  rw [nativeMetricPair_directional_expansion g q X Y Z hY hZ,
    nativeMetricPair_nativeChartBilinear g q (leviCivitaFormula g Y X) Z,
    nativeMetricPair_nativeChartBilinear g q Y (leviCivitaFormula g Z X),
    chartVector_at_center q (leviCivitaFormula g Y X),
    chartVector_at_center q (leviCivitaFormula g Z X),
    nativeLeviCivita_coordinate_vector, nativeLeviCivita_coordinate_vector,
    nativeChartMetricBilinear_add_left, nativeChartMetricBilinear_add_right]
  linarith

def nativeKoszulScalar (X Y Z : VectorField (n := n) (M := M)) (q : M) : ℝ :=
  mvfderiv (𝓡 n) (fun x => g.tensor x (Y x) (Z x)) q (X q) +
  mvfderiv (𝓡 n) (fun x => g.tensor x (X x) (Z x)) q (Y q) -
  mvfderiv (𝓡 n) (fun x => g.tensor x (X x) (Y x)) q (Z q) +
  g.tensor q (_root_.VectorField.mlieBracket (𝓡 n) X Y q) (Z q) -
  g.tensor q (_root_.VectorField.mlieBracket (𝓡 n) Y Z q) (X q) +
  g.tensor q (_root_.VectorField.mlieBracket (𝓡 n) Z X q) (Y q)

/-- The literal original formula satisfies the intrinsic Koszul identity.
Each occurrence uses the same three actual vector fields and original metric. -/
theorem nativeLeviCivita_koszul (q : M)
    (X Y Z : VectorField (n := n) (M := M))
    (hX : ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n)) ∞
      (fun x => (⟨x, X x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n)))) q)
    (hY : ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n)) ∞
      (fun x => (⟨x, Y x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n)))) q)
    (hZ : ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n)) ∞
      (fun x => (⟨x, Z x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n)))) q) :
    2 * g.tensor q (leviCivitaFormula g Y X q) (Z q) = nativeKoszulScalar g X Y Z q := by
  have h1 := nativeLeviCivita_metricCompatibility g q X Y Z hY hZ
  have h2 := nativeLeviCivita_metricCompatibility g q Y X Z hX hZ
  have h3 := nativeLeviCivita_metricCompatibility g q Z X Y hX hY
  have ht1 := congrArg (fun v : TangentSpace (𝓡 n) q => g.tensor q v (Z q))
    (nativeLeviCivita_torsion g X Y q)
  have ht2 := congrArg (fun v : TangentSpace (𝓡 n) q => g.tensor q v (X q))
    (nativeLeviCivita_torsion g Y Z q)
  have ht3 := congrArg (fun v : TangentSpace (𝓡 n) q => g.tensor q v (Y q))
    (nativeLeviCivita_torsion g Z X q)
  simp only [map_sub, ContinuousLinearMap.sub_apply] at ht1 ht2 ht3
  have hs1 := g.symmetric q (Y q) (leviCivitaFormula g Z X q)
  have hs2 := g.symmetric q (X q) (leviCivitaFormula g Z Y q)
  have hs3 := g.symmetric q (X q) (leviCivitaFormula g Y Z q)
  unfold nativeKoszulScalar
  linarith

/-- The intrinsic right side is smooth on the original local smooth fields.
This supplies fixed-chart scalar coordinates for the original LC field. -/
theorem nativeKoszulScalar_contMDiffAt
    (X Y Z : VectorField (n := n) (M := M)) (q : M)
    (hX : ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n)) ∞
      (fun x => (⟨x, X x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n)))) q)
    (hY : ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n)) ∞
      (fun x => (⟨x, Y x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n)))) q)
    (hZ : ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n)) ∞
      (fun x => (⟨x, Z x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n)))) q) :
    ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ (nativeKoszulScalar g X Y Z) q := by
  letI nativeKoszulSecondSmoothness : IsManifold (𝓡 n) (minSmoothness ℝ 2) M := by
    simpa only [minSmoothness_of_isRCLikeNormedField] using
      (inferInstance : IsManifold (𝓡 n) 2 M)
  letI nativeKoszulSmoothSuccessor : IsManifold (𝓡 n) (∞ + 1) M := by
    simpa using (inferInstance : IsManifold (𝓡 n) ∞ M)
  have hXY : ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n)) ∞
      (fun x => (⟨x, _root_.VectorField.mlieBracket (𝓡 n) X Y x⟩ :
        TotalSpace (Model n) (TangentSpace (𝓡 n)))) q :=
    hX.mlieBracket_vectorField (m := (⊤ : ℕ∞)) (n := (⊤ : ℕ∞)) hY (by simp)
  have hYZ : ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n)) ∞
      (fun x => (⟨x, _root_.VectorField.mlieBracket (𝓡 n) Y Z x⟩ :
        TotalSpace (Model n) (TangentSpace (𝓡 n)))) q :=
    hY.mlieBracket_vectorField (m := (⊤ : ℕ∞)) (n := (⊤ : ℕ∞)) hZ (by simp)
  have hZX : ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n)) ∞
      (fun x => (⟨x, _root_.VectorField.mlieBracket (𝓡 n) Z X x⟩ :
        TotalSpace (Model n) (TangentSpace (𝓡 n)))) q :=
    hZ.mlieBracket_vectorField (m := (⊤ : ℕ∞)) (n := (⊤ : ℕ∞)) hX (by simp)
  have h1 := nativeScalar_directionalDerivative_contMDiffAt
    (fun x => g.tensor x (Y x) (Z x)) X q (nativeMetricPair_contMDiffAt g Y Z q hY hZ) hX
  have h2 := nativeScalar_directionalDerivative_contMDiffAt
    (fun x => g.tensor x (X x) (Z x)) Y q (nativeMetricPair_contMDiffAt g X Z q hX hZ) hY
  have h3 := nativeScalar_directionalDerivative_contMDiffAt
    (fun x => g.tensor x (X x) (Y x)) Z q (nativeMetricPair_contMDiffAt g X Y q hX hY) hZ
  have h4 := nativeMetricPair_contMDiffAt g (_root_.VectorField.mlieBracket (𝓡 n) X Y) Z q hXY hZ
  have h5 := nativeMetricPair_contMDiffAt g (_root_.VectorField.mlieBracket (𝓡 n) Y Z) X q hYZ hX
  have h6 := nativeMetricPair_contMDiffAt g (_root_.VectorField.mlieBracket (𝓡 n) Z X) Y q hZX hY
  exact ((((h1.add h2).sub h3).add h4).sub h5).add h6

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
