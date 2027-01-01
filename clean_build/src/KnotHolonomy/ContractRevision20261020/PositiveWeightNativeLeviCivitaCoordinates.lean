import KnotHolonomy.ContractRevision20261020.NativeChartLieBracket

/-!
Exact tangent coordinates and torsion identity of the original Levi-Civita
formula. The manifold Lie bracket is the original Mathlib bracket; its inverse
chart derivative is cancelled by the actual tangent chart derivative.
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

theorem tangentCoordinates_apply_eq_mfderiv (q : M) (v : TangentSpace (𝓡 n) q) :
    tangentCoordinates q v =
      mfderiv (𝓡 n) 𝓘(ℝ, Model n) (extChartAt (𝓡 n) q) q v := by
  let e := trivializationAt (Model n) (TangentSpace (𝓡 n)) q
  change (e ⟨q, v⟩).2 = _
  rw [← TangentBundle.continuousLinearMapAt_trivializationAt (I := 𝓡 n)
    (mem_chart_source (Model n) q)]
  exact (e.continuousLinearMapAt_apply_of_mem ℝ
    (mem_baseSet_trivializationAt (Model n) (TangentSpace (𝓡 n)) q) v).symm

theorem chartVector_at_center (q : M) (X : VectorField (n := n) (M := M)) :
    chartVector q X ((extChartAt (𝓡 n) q) q) = tangentCoordinates q (X q) := by
  have hbase : (extChartAt (𝓡 n) q).symm ((extChartAt (𝓡 n) q) q) = q :=
    extChartAt_to_inv (I := 𝓡 n) q
  unfold chartVector
  rw [hbase]
  change mfderiv (𝓡 n) 𝓘(ℝ, Model n) (extChartAt (𝓡 n) q) q (X q) = _
  exact (tangentCoordinates_apply_eq_mfderiv q (X q)).symm

theorem chartFrame_at_center_eq_tangentFrame (q : M) (i : Fin n) :
    chartFrame q ((extChartAt (𝓡 n) q) q) i = tangentFrame q i := by
  have hbase : (extChartAt (𝓡 n) q).symm ((extChartAt (𝓡 n) q) q) = q :=
    extChartAt_to_inv (I := 𝓡 n) q
  change tangentSpaceCast (𝓡 n) ((extChartAt (𝓡 n) q).symm ((extChartAt (𝓡 n) q) q)) q
    (chartFrame q ((extChartAt (𝓡 n) q) q) i) = tangentFrame q i
  rw [chartFrame_eq_native_symmL q _ (mem_extChartAt_target q)]
  rw [hbase]
  change (trivializationAt (Model n) (TangentSpace (𝓡 n)) q).symmL ℝ q
    (EuclideanSpace.basisFun (Fin n) ℝ i) = tangentFrame q i
  rw [Trivialization.symmL_apply
    (trivializationAt (Model n) (TangentSpace (𝓡 n)) q)
    (mem_baseSet_trivializationAt (Model n) (TangentSpace (𝓡 n)) q)]
  rfl

theorem inverse_chart_pullback_fderiv_eq_chartVector (q : M)
    (X : VectorField (n := n) (M := M)) :
    fderiv ℝ
      (_root_.VectorField.mpullbackWithin 𝓘(ℝ, Model n) (𝓡 n)
        (extChartAt (𝓡 n) q).symm X (Set.range (𝓡 n)))
      ((extChartAt (𝓡 n) q) q) =
      fderiv ℝ (chartVector q X) ((extChartAt (𝓡 n) q) q) := by
  have heq :
      _root_.VectorField.mpullbackWithin 𝓘(ℝ, Model n) (𝓡 n)
        (extChartAt (𝓡 n) q).symm X (Set.range (𝓡 n)) =ᶠ[
          𝓝 ((extChartAt (𝓡 n) q) q)] chartVector q X :=
    Filter.eventuallyEq_of_mem (extChartAt_target_mem_nhds q)
      (fun z hz => inverse_chart_pullback_eq_chartVector q X z hz)
  exact heq.fderiv_eq

set_option backward.isDefEq.respectTransparency.instanceSearchTypes false in
/-- The same actual coordinate map sends the original manifold bracket to
the actual coordinate Fréchet-derivative bracket. -/
theorem nativeMlieBracket_coordinates (q : M)
    (X Y : VectorField (n := n) (M := M)) :
    tangentCoordinates q (_root_.VectorField.mlieBracket (𝓡 n) X Y q) =
      fderiv ℝ (chartVector q Y) ((extChartAt (𝓡 n) q) q)
        (chartVector q X ((extChartAt (𝓡 n) q) q)) -
      fderiv ℝ (chartVector q X) ((extChartAt (𝓡 n) q) q)
        (chartVector q Y ((extChartAt (𝓡 n) q) q)) := by
  rw [tangentCoordinates_apply_eq_mfderiv]
  unfold _root_.VectorField.mlieBracket
  rw [_root_.VectorField.mlieBracketWithin_apply]
  rw [(isInvertible_mfderiv_extChartAt (I := 𝓡 n)
    (mem_extChartAt_source q)).self_apply_inverse]
  have huniv : (extChartAt (𝓡 n) q).symm ⁻¹' (Set.univ : Set M) ∩
      Set.range (𝓡 n) = Set.univ := by
    simp only [Set.preimage_univ, ModelWithCorners.range_eq_univ, Set.univ_inter]
  rw [huniv, _root_.VectorField.lieBracketWithin_univ, _root_.VectorField.lieBracket,
    inverse_chart_pullback_fderiv_eq_chartVector,
    inverse_chart_pullback_fderiv_eq_chartVector,
    inverse_chart_pullback_eq_chartVector q X _ (mem_extChartAt_target q),
    inverse_chart_pullback_eq_chartVector q Y _ (mem_extChartAt_target q)]

/-- This is a coordinate identity for the literal original formula, with its
actual Christoffel expression and both actual vector fields unchanged. -/
theorem nativeLeviCivita_coordinates (g : SmoothMetric (n := n) M) (q : M)
    (Y X : VectorField (n := n) (M := M)) :
    tangentCoordinates q (leviCivitaFormula g Y X q) =
      ∑ out : Fin n,
        ((fderiv ℝ (chartVector q Y) ((extChartAt (𝓡 n) q) q)
            (chartVector q X ((extChartAt (𝓡 n) q) q))) out +
          ∑ i : Fin n, ∑ j : Fin n,
            christoffel g q ((extChartAt (𝓡 n) q) q) out i j *
              chartVector q X ((extChartAt (𝓡 n) q) q) i *
              chartVector q Y ((extChartAt (𝓡 n) q) q) j) •
        EuclideanSpace.basisFun (Fin n) ℝ out := by
  simp only [leviCivitaFormula, map_sum, map_smul,
    chartFrame_at_center_eq_tangentFrame, tangentFrame,
    ContinuousLinearEquiv.apply_symm_apply]

theorem nativeChristoffel_contraction_symmetric
    (g : SmoothMetric (n := n) M) (q : M) (z : Model n)
    (x y : Model n) (out : Fin n) :
    (∑ i : Fin n, ∑ j : Fin n, christoffel g q z out i j * x i * y j) =
      ∑ i : Fin n, ∑ j : Fin n, christoffel g q z out i j * y i * x j := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [christoffel_symmetric g q z out j i]
  ring

/-- Torsion vanishes for the ORIGINAL varying-chart formula. This equality
uses the same actual fields and original manifold Lie bracket throughout. -/
theorem nativeLeviCivita_torsion (g : SmoothMetric (n := n) M)
    (X Y : VectorField (n := n) (M := M)) (q : M) :
    leviCivitaFormula g Y X q - leviCivitaFormula g X Y q =
      _root_.VectorField.mlieBracket (𝓡 n) X Y q := by
  apply (tangentCoordinates q).injective
  rw [map_sub, nativeLeviCivita_coordinates, nativeLeviCivita_coordinates,
    nativeMlieBracket_coordinates, ← Finset.sum_sub_distrib]
  let u := fderiv ℝ (chartVector q Y) ((extChartAt (𝓡 n) q) q)
    (chartVector q X ((extChartAt (𝓡 n) q) q))
  let v := fderiv ℝ (chartVector q X) ((extChartAt (𝓡 n) q) q)
    (chartVector q Y ((extChartAt (𝓡 n) q) q))
  calc
    _ = ∑ out : Fin n, (u out - v out) • EuclideanSpace.basisFun (Fin n) ℝ out := by
      apply Finset.sum_congr rfl
      intro out hout
      rw [nativeChristoffel_contraction_symmetric g q ((extChartAt (𝓡 n) q) q)
        (chartVector q X ((extChartAt (𝓡 n) q) q))
        (chartVector q Y ((extChartAt (𝓡 n) q) q)) out, ← sub_smul]
      congr 1
      change u out + _ - (v out + _) = u out - v out
      ring
    _ = u - v := by
      simpa only [EuclideanSpace.basisFun_repr, WithLp.ofLp_sub, Pi.sub_apply] using
        (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (u - v)

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
