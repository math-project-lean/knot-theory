import KnotHolonomy.ProofExecution20261113.OriginalOneActualDenseScalarCorrectionMeetsEveryOpenOrbitNeighborhood

noncomputable section

open Set Filter
open KnotHolonomy.ProofExecution20261113.OriginalOneActualDenseScalarCorrectionMeetsEveryOpenOrbitNeighborhood
open scoped _root_.Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 14000000

namespace KnotHolonomy.ProofExecution20261113.OriginalTheExponentialGaugeReachesAnyFixedDenseScalarSubspace

universe u

/- The exponential is taken in the algebra of bounded endomorphisms
of the augmented space. Evaluation at the point (x,1) is a bounded
linear operation on that algebra. Keeping the evaluation outside exp
allows the strict derivative to be taken at the zero operator. -/

private theorem exponential_of_linear_family
    {W Y : Type u}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (L : W →L[ℝ] (Y →L[ℝ] Y)) :
    HasStrictFDerivAt (fun w => @NormedSpace.exp (Y →L[ℝ] Y) _ _
        (@NonUnitalSeminormedRing.toIsTopologicalRing (Y →L[ℝ] Y)
          (@SeminormedRing.toNonUnitalSeminormedRing (Y →L[ℝ] Y)
            (ContinuousLinearMap.toSeminormedRing (𝕜 := ℝ) (E := Y)))) (L w)) L 0 := by
  have hzero :
      HasStrictFDerivAt (@NormedSpace.exp (Y →L[ℝ] Y) _ _
          (@NonUnitalSeminormedRing.toIsTopologicalRing (Y →L[ℝ] Y)
            (@SeminormedRing.toNonUnitalSeminormedRing (Y →L[ℝ] Y)
              (ContinuousLinearMap.toSeminormedRing (𝕜 := ℝ) (E := Y)))))
        (1 : (Y →L[ℝ] Y) →L[ℝ] (Y →L[ℝ] Y)) (L 0) := by
    rw [map_zero]
    exact hasStrictFDerivAt_exp_zero
  have hL : HasStrictFDerivAt (fun w => L w) L 0 :=
    L.hasStrictFDerivAt
  have hcomp := hzero.comp (0 : W) hL
  have hid :
      (1 : (Y →L[ℝ] Y) →L[ℝ] (Y →L[ℝ] Y)).comp L = L := by
    apply ContinuousLinearMap.ext
    intro w
    rfl
  rw [hid] at hcomp
  exact hcomp

private theorem evaluated_exponential_of_linear_family
    {W Y : Type u}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (L : W →L[ℝ] (Y →L[ℝ] Y)) (y : Y) :
    HasStrictFDerivAt (fun w => @NormedSpace.exp (Y →L[ℝ] Y) _ _
        (@NonUnitalSeminormedRing.toIsTopologicalRing (Y →L[ℝ] Y)
          (@SeminormedRing.toNonUnitalSeminormedRing (Y →L[ℝ] Y)
            (ContinuousLinearMap.toSeminormedRing (𝕜 := ℝ) (E := Y)))) (L w) y)
      (L.flip y) 0 := by
  let ev : (Y →L[ℝ] Y) →L[ℝ] Y := ContinuousLinearMap.apply ℝ Y y
  have hev :
      HasStrictFDerivAt (fun T => ev T) ev (@NormedSpace.exp (Y →L[ℝ] Y) _ _
          (@NonUnitalSeminormedRing.toIsTopologicalRing (Y →L[ℝ] Y)
            (@SeminormedRing.toNonUnitalSeminormedRing (Y →L[ℝ] Y)
              (ContinuousLinearMap.toSeminormedRing (𝕜 := ℝ) (E := Y)))) (L 0)) :=
    ev.hasStrictFDerivAt
  have hcomp := hev.comp (0 : W) (exponential_of_linear_family L)
  have hflip : ev.comp L = L.flip y := by
    apply ContinuousLinearMap.ext
    intro w
    rfl
  rw [hflip] at hcomp
  exact hcomp

/-- The last coordinate is fixed at one before differentiation. It
contributes precisely the negative of the inhomogeneous direction. -/
private theorem first_component_of_augmented_generator
    {Ah W : Type u}
    [NormedAddCommGroup Ah] [NormedSpace ℝ Ah]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (dA : W →L[ℝ] Ah)
    (bracket : W →L[ℝ] Ah →L[ℝ] Ah)
    (H : W →L[ℝ] ((Ah × ℝ) →L[ℝ] (Ah × ℝ)))
    (hH : ∀ ξ p, H ξ p = (bracket ξ p.1 - p.2 • dA ξ, 0))
    (x : Ah) :
    (ContinuousLinearMap.fst ℝ Ah ℝ).comp (H.flip (x, 1)) =
      bracket.flip x - dA := by
  apply ContinuousLinearMap.ext
  intro ξ
  change (H ξ (x, 1)).1 = bracket ξ x - dA ξ
  rw [hH]
  change bracket ξ x - (1 : ℝ) • dA ξ = bracket ξ x - dA ξ
  rw [one_smul]

/-- Strict derivative of the orbit at a fixed point, in the original
parameter space, prior to applying the scalar equation. -/
private theorem strict_orbit_derivative
    {Ah W : Type u}
    [NormedAddCommGroup Ah] [NormedSpace ℝ Ah] [CompleteSpace Ah]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (dA : W →L[ℝ] Ah)
    (bracket : W →L[ℝ] Ah →L[ℝ] Ah)
    (H : W →L[ℝ] ((Ah × ℝ) →L[ℝ] (Ah × ℝ)))
    (hH : ∀ ξ p, H ξ p = (bracket ξ p.1 - p.2 • dA ξ, 0))
    (x : Ah) :
    HasStrictFDerivAt
      (fun ξ => (@NormedSpace.exp ((Ah × ℝ) →L[ℝ] (Ah × ℝ)) _ _
          (@NonUnitalSeminormedRing.toIsTopologicalRing ((Ah × ℝ) →L[ℝ] (Ah × ℝ))
            (@SeminormedRing.toNonUnitalSeminormedRing ((Ah × ℝ) →L[ℝ] (Ah × ℝ))
              (ContinuousLinearMap.toSeminormedRing (𝕜 := ℝ) (E := (Ah × ℝ))))) (H ξ) (x, 1)).1)
      (bracket.flip x - dA) 0 := by
  have heval := evaluated_exponential_of_linear_family H (x, 1)
  have hfst :
      HasStrictFDerivAt (fun p : Ah × ℝ => p.1)
        (ContinuousLinearMap.fst ℝ Ah ℝ) (@NormedSpace.exp ((Ah × ℝ) →L[ℝ] (Ah × ℝ)) _ _
            (@NonUnitalSeminormedRing.toIsTopologicalRing ((Ah × ℝ) →L[ℝ] (Ah × ℝ))
              (@SeminormedRing.toNonUnitalSeminormedRing ((Ah × ℝ) →L[ℝ] (Ah × ℝ))
                (ContinuousLinearMap.toSeminormedRing (𝕜 := ℝ) (E := (Ah × ℝ))))) (H 0) (x, 1)) :=
    (ContinuousLinearMap.fst ℝ Ah ℝ).hasStrictFDerivAt
  have hcomp := hfst.comp (0 : W) heval
  rw [first_component_of_augmented_generator dA bracket H hH x] at hcomp
  exact hcomp

/-- The identification of the inhomogeneous part uses only the
given equation on the original parameter space. -/
private theorem scalar_linear_part
    {Ah W V : Type u}
    [NormedAddCommGroup Ah] [NormedSpace ℝ Ah]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Ehigh : W ≃L[ℝ] V)
    (dA : W →L[ℝ] Ah)
    (gauge : Ah →L[ℝ] V)
    (hcomp : gauge.comp dA = Ehigh.toContinuousLinearMap)
    (B : W →L[ℝ] Ah) :
    gauge.comp ((B - dA).comp Ehigh.symm.toContinuousLinearMap) =
      gauge.comp (B.comp Ehigh.symm.toContinuousLinearMap) -
        ContinuousLinearMap.id ℝ V := by
  apply ContinuousLinearMap.ext
  intro η
  have hright : gauge (dA (Ehigh.symm η)) = η := by
    change (gauge.comp dA) (Ehigh.symm η) = η
    rw [hcomp]
    exact Ehigh.apply_symm_apply η
  change gauge (B (Ehigh.symm η) - dA (Ehigh.symm η)) =
    gauge (B (Ehigh.symm η)) - η
  rw [map_sub, hright]

private theorem strict_scalar_derivative
    {Ah W V : Type u}
    [NormedAddCommGroup Ah] [NormedSpace ℝ Ah] [CompleteSpace Ah]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Ehigh : W ≃L[ℝ] V)
    (dA : W →L[ℝ] Ah)
    (gauge : Ah →L[ℝ] V)
    (hcomp : gauge.comp dA = Ehigh.toContinuousLinearMap)
    (bracket : W →L[ℝ] Ah →L[ℝ] Ah)
    (H : W →L[ℝ] ((Ah × ℝ) →L[ℝ] (Ah × ℝ)))
    (hH : ∀ ξ p, H ξ p = (bracket ξ p.1 - p.2 • dA ξ, 0))
    (x : Ah) :
    HasStrictFDerivAt
      (fun η => gauge (@NormedSpace.exp ((Ah × ℝ) →L[ℝ] (Ah × ℝ)) _ _
          (@NonUnitalSeminormedRing.toIsTopologicalRing ((Ah × ℝ) →L[ℝ] (Ah × ℝ))
            (@SeminormedRing.toNonUnitalSeminormedRing ((Ah × ℝ) →L[ℝ] (Ah × ℝ))
              (ContinuousLinearMap.toSeminormedRing (𝕜 := ℝ) (E := (Ah × ℝ))))) (H (Ehigh.symm η)) (x, 1)).1)
      (gauge.comp ((bracket.flip x).comp Ehigh.symm.toContinuousLinearMap)
        - ContinuousLinearMap.id ℝ V) 0 := by
  let orbit := fun ξ : W => (@NormedSpace.exp ((Ah × ℝ) →L[ℝ] (Ah × ℝ)) _ _
      (@NonUnitalSeminormedRing.toIsTopologicalRing ((Ah × ℝ) →L[ℝ] (Ah × ℝ))
        (@SeminormedRing.toNonUnitalSeminormedRing ((Ah × ℝ) →L[ℝ] (Ah × ℝ))
          (ContinuousLinearMap.toSeminormedRing (𝕜 := ℝ) (E := (Ah × ℝ))))) (H ξ) (x, 1)).1
  have horbit :
      HasStrictFDerivAt orbit (bracket.flip x - dA) (Ehigh.symm 0) := by
    rw [map_zero]
    exact strict_orbit_derivative dA bracket H hH x
  have hinv : HasStrictFDerivAt (fun η => Ehigh.symm η)
      Ehigh.symm.toContinuousLinearMap 0 :=
    Ehigh.symm.toContinuousLinearMap.hasStrictFDerivAt
  have hparam := horbit.comp (0 : V) hinv
  have hgauge : HasStrictFDerivAt (fun y => gauge y) gauge
      (orbit (Ehigh.symm 0)) :=
    gauge.hasStrictFDerivAt
  have hresult := hgauge.comp (0 : V) hparam
  rw [scalar_linear_part Ehigh dA gauge hcomp (bracket.flip x)] at hresult
  exact hresult

/-- All the compactness needed for the correction comes from freezing
the second bracket input. In particular, no compactness of the
inhomogeneous map is required. -/
private theorem compact_scalar_part
    {Ah W V : Type u}
    [NormedAddCommGroup Ah] [NormedSpace ℝ Ah]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Ehigh : W ≃L[ℝ] V)
    (gauge : Ah →L[ℝ] V)
    (bracket : W →L[ℝ] Ah →L[ℝ] Ah)
    (x : Ah) (hcompact : IsCompactOperator (fun ξ => bracket ξ x)) :
    IsCompactOperator
      (gauge.comp ((bracket.flip x).comp Ehigh.symm.toContinuousLinearMap)) := by
  have hpre : IsCompactOperator (fun η => bracket (Ehigh.symm η) x) :=
    hcompact.comp_clm Ehigh.symm.toContinuousLinearMap
  have hpost :
      IsCompactOperator (fun η => gauge (bracket (Ehigh.symm η) x)) :=
    hpre.clm_comp gauge
  exact hpost

/-- A prescribed neighborhood is in the original product topology.
One may shrink it before selecting the scalar parameter without
changing the finite-dimensional correction. -/
private theorem transport_scalar_choice
    {W V : Type u}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Ehigh : W ≃L[ℝ] V) (D : Submodule ℝ V) (b : W → V)
    (hchoice : ∀ T : Set V, T ∈ 𝓝 0 → ∃ η ∈ T, b (Ehigh.symm η) ∈ D) :
    ∀ O : Set W, O ∈ 𝓝 0 → ∃ ξ ∈ O, b ξ ∈ D := by
  intro O hO
  have hlim : Tendsto Ehigh.symm (𝓝 0) (𝓝 0) := by
    have h := Ehigh.symm.continuous.tendsto (0 : V)
    rw [map_zero] at h
    exact h
  have hpre : Ehigh.symm ⁻¹' O ∈ 𝓝 (0 : V) :=
    hlim hO
  obtain ⟨η, hη, hscalar⟩ := hchoice (Ehigh.symm ⁻¹' O) hpre
  exact ⟨Ehigh.symm η, hη, hscalar⟩

/-- The linearization and the repaired inverse refer to the same
scalar equation. The correction is fixed before a neighborhood of
the original parameters is prescribed. -/
private theorem repair_in_scalar_coordinates
    {W V : Type u}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (D : Submodule ℝ V) (hD : Dense (D : Set V))
    (Ehigh : W ≃L[ℝ] V) (b : W → V)
    (K : V →L[ℝ] V)
    (hK : IsCompactOperator K)
    (hd : HasStrictFDerivAt (fun η => b (Ehigh.symm η))
      (K - ContinuousLinearMap.id ℝ V) 0) :
    let a := fun η => b (Ehigh.symm η)
    (∃ F : V →L[ℝ] V,
      let G := fun η => F η - a η
      FiniteDimensional ℝ F.range ∧ F.range ≤ D ∧
      Function.Bijective (F - (K - ContinuousLinearMap.id ℝ V)) ∧
      Filter.map G (𝓝 0) = 𝓝 (-a 0) ∧
      ∀ O : Set V, O ∈ 𝓝 0 → ∃ η ∈ O, a η ∈ D) ∧
    ∀ O : Set W, O ∈ 𝓝 0 → ∃ ξ ∈ O, b ξ ∈ D := by
  let a := fun η => b (Ehigh.symm η)
  have hrepair :=
    one_actual_dense_scalar_correction_meets_every_open_orbit_neighborhood
      V D hD a K hK hd
  refine ⟨hrepair, ?_⟩
  obtain ⟨_F, _hfin, _hrange, _hbij, _hmap, hchoice⟩ := hrepair
  exact transport_scalar_choice Ehigh D b hchoice

/-- At each point with compact bracket the actual exponential orbit
meets a prescribed dense scalar subspace arbitrarily close to the
identity parameter. The scalar derivative and the finite repair are
retained for local inversion on this very orbit. -/
theorem the_exponential_gauge_reaches_any_fixed_dense_scalar_subspace :
  ∀ (Ah U V : Type u)
    [NormedAddCommGroup Ah] [InnerProductSpace ℝ Ah] [CompleteSpace Ah]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (D : Submodule ℝ V), Dense (D : Set V) →
  ∀ (Ehigh : (U × ℝ) ≃L[ℝ] V) (dA : (U × ℝ) →L[ℝ] Ah)
    (gauge : Ah →L[ℝ] V), gauge.comp dA = Ehigh.toContinuousLinearMap →
  ∀ (bracket : (U × ℝ) →L[ℝ] Ah →L[ℝ] Ah)
    (H : (U × ℝ) →L[ℝ] ((Ah × ℝ) →L[ℝ] (Ah × ℝ))),
    (∀ ξ p, H ξ p = (bracket ξ p.1 - p.2 • dA ξ, 0)) →
    let act := fun p : Ah × (U × ℝ) => (@NormedSpace.exp ((Ah × ℝ) →L[ℝ] (Ah × ℝ)) _ _
        (@NonUnitalSeminormedRing.toIsTopologicalRing ((Ah × ℝ) →L[ℝ] (Ah × ℝ))
          (@SeminormedRing.toNonUnitalSeminormedRing ((Ah × ℝ) →L[ℝ] (Ah × ℝ))
            (ContinuousLinearMap.toSeminormedRing (𝕜 := ℝ) (E := (Ah × ℝ))))) (H p.2) (p.1, 1)).1
    ∀ x : Ah, IsCompactOperator (fun ξ => bracket ξ x) →
      let a := fun η : V => gauge (act (x, Ehigh.symm η))
      let K := gauge.comp ((bracket.flip x).comp Ehigh.symm.toContinuousLinearMap)
      IsCompactOperator K ∧
      HasStrictFDerivAt a (K - ContinuousLinearMap.id ℝ V) 0 ∧
      (∃ F : V →L[ℝ] V,
        let G := fun η => F η - a η
        FiniteDimensional ℝ F.range ∧ F.range ≤ D ∧
        Function.Bijective (F - (K - ContinuousLinearMap.id ℝ V)) ∧
        Filter.map G (𝓝 0) = 𝓝 (-a 0) ∧
        ∀ O : Set V, O ∈ 𝓝 0 → ∃ η ∈ O, a η ∈ D) ∧
      ∀ O : Set (U × ℝ), O ∈ 𝓝 0 → ∃ ξ ∈ O, gauge (act (x, ξ)) ∈ D := by
  intro Ah U V _ _ _ _ _ _ _ _ _ D hD Ehigh dA gauge hcomp bracket H hH act x hcompact
  let b := fun ξ : U × ℝ => gauge (act (x, ξ))
  let a := fun η : V => b (Ehigh.symm η)
  let K : V →L[ℝ] V :=
    gauge.comp ((bracket.flip x).comp Ehigh.symm.toContinuousLinearMap)
  have hK : IsCompactOperator K :=
    compact_scalar_part Ehigh gauge bracket x hcompact
  have hd : HasStrictFDerivAt a (K - ContinuousLinearMap.id ℝ V) 0 :=
    strict_scalar_derivative Ehigh dA gauge hcomp bracket H hH x
  refine ⟨hK, hd, ?_⟩
  exact repair_in_scalar_coordinates D hD Ehigh b K hK hd

private theorem checkedExpected :
  ∀ (Ah U V : Type u)
    [NormedAddCommGroup Ah] [InnerProductSpace ℝ Ah] [CompleteSpace Ah]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (D : Submodule ℝ V), Dense (D : Set V) →
  ∀ (Ehigh : (U × ℝ) ≃L[ℝ] V) (dA : (U × ℝ) →L[ℝ] Ah)
    (gauge : Ah →L[ℝ] V), gauge.comp dA = Ehigh.toContinuousLinearMap →
  ∀ (bracket : (U × ℝ) →L[ℝ] Ah →L[ℝ] Ah)
    (H : (U × ℝ) →L[ℝ] ((Ah × ℝ) →L[ℝ] (Ah × ℝ))),
    (∀ ξ p, H ξ p = (bracket ξ p.1 - p.2 • dA ξ, 0)) →
    let act := fun p : Ah × (U × ℝ) => (@NormedSpace.exp ((Ah × ℝ) →L[ℝ] (Ah × ℝ)) _ _
        (@NonUnitalSeminormedRing.toIsTopologicalRing ((Ah × ℝ) →L[ℝ] (Ah × ℝ))
          (@SeminormedRing.toNonUnitalSeminormedRing ((Ah × ℝ) →L[ℝ] (Ah × ℝ))
            (ContinuousLinearMap.toSeminormedRing (𝕜 := ℝ) (E := (Ah × ℝ))))) (H p.2) (p.1, 1)).1
    ∀ x : Ah, IsCompactOperator (fun ξ => bracket ξ x) →
      let a := fun η : V => gauge (act (x, Ehigh.symm η))
      let K := gauge.comp ((bracket.flip x).comp Ehigh.symm.toContinuousLinearMap)
      IsCompactOperator K ∧
      HasStrictFDerivAt a (K - ContinuousLinearMap.id ℝ V) 0 ∧
      (∃ F : V →L[ℝ] V,
        let G := fun η => F η - a η
        FiniteDimensional ℝ F.range ∧ F.range ≤ D ∧
        Function.Bijective (F - (K - ContinuousLinearMap.id ℝ V)) ∧
        Filter.map G (𝓝 0) = 𝓝 (-a 0) ∧
        ∀ O : Set V, O ∈ 𝓝 0 → ∃ η ∈ O, a η ∈ D) ∧
      ∀ O : Set (U × ℝ), O ∈ 𝓝 0 → ∃ ξ ∈ O, gauge (act (x, ξ)) ∈ D := the_exponential_gauge_reaches_any_fixed_dense_scalar_subspace.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheExponentialGaugeReachesAnyFixedDenseScalarSubspace
