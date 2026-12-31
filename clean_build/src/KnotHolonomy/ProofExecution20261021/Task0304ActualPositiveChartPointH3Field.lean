import KnotHolonomy.ProofExecution20261021.Task0304ActualEuclideanPointH3Generator
import KnotHolonomy.ProofExecution20261021.Task0304ActualChartCompactSupportTransport
import KnotHolonomy.ProofExecution20261021.Task0304ActualPositiveLinearPointH3
import KnotHolonomy.ProofExecution20261021.Task0304ActualLocalDerivativePointH3

/-! Source-only positive C1 chart action on one literal point-H3 translation field.
No W fundamental class, boundary delta span, or canonical adoption is asserted. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualPositiveChartPointH3Field

private abbrev m781E := EuclideanSpace ℝ (Fin 3)
private abbrev m781Y : Type u := ULift.{u} m781E
private abbrev m781R : ModuleCat.{u} ℚ :=
  ModuleCat.of ℚ (ULift.{u} ℚ)
private abbrev m781C : TopCat.{u} ⥤
    ChainComplex (ModuleCat.{u} ℚ) ℕ :=
  (singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj m781R.{u}
private abbrev m781Point (x : m781Y.{u}) :=
  KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair.actualSingularPair
    m781Y.{u} (Set.ofPred (fun y : m781Y.{u} => y ≠ x))
private abbrev m781PunctureOn (A : Set m781Y.{u}) (x : m781Y.{u}) : Set ↥A :=
  Set.ofPred (fun y : ↥A => y.val ≠ x)
private abbrev m781On (A : Set m781Y.{u}) (x : m781Y.{u}) :=
  KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair.actualSingularPair
    ↥A (m781PunctureOn.{u} A x)
private abbrev m781Q (P : SSetPair.{u}) :=
  P.chainComplex (C := ModuleCat.{u} ℚ) m781R.{u}
private abbrev m781Pi (P : SSetPair.{u}) :=
  P.chainComplexπ (C := ModuleCat.{u} ℚ) m781R.{u}
private def m781AmbientInclusion (A : Set m781Y.{u}) : TopCat.of ↥A ⟶ TopCat.of m781Y.{u} :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

-- This uses the FIRST FX branch of M760, not its separate H4 ball branch.
private theorem m781_ball_to_point_I (B : Set m781Y.{u}) (hB : IsOpen B)
    (x : m781Y.{u}) (hx : x ∈ B) :
    ∃ I : m781Q.{u} (m781On.{u} B x) ⟶ m781Q.{u} (m781Point.{u} x),
      m781Pi.{u} (m781On.{u} B x) ≫ I =
        m781C.{u}.map (m781AmbientInclusion.{u} B) ≫ m781Pi.{u} (m781Point.{u} x) ∧
      IsIso (HomologicalComplex.homologyMap I 3) := by
  have hK : IsCompact ({x} : Set m781Y.{u}) := isCompact_singleton
  have hKB : ({x} : Set m781Y.{u}) ⊆
      (OpenPartialHomeomorph.ofSet B hB).source := by
    intro y hy
    have hyx : y = x := Set.mem_singleton_iff.mp hy
    subst y
    exact hx
  rcases
    KnotHolonomy.ProofExecution20261021.Task0304ActualChartCompactSupportTransport.actual_chart_compact_support_transport
      m781Y.{u} (OpenPartialHomeomorph.ofSet B hB) ({x} : Set m781Y.{u}) hK hKB with
    ⟨_, _, _, FX, FY, Phi, hFX, hFY, hPhi, hFX3, hFY3, hRest⟩
  exact ⟨FX, hFX, hFX3⟩

private def m781SubtypeInclusion (A U : Set m781Y.{u}) (hAU : A ⊆ U) :
    TopCat.of ↥A ⟶ TopCat.of ↥U :=
  TopCat.ofHom ⟨fun y => ⟨y.val, hAU y.property⟩,
    continuous_subtype_val.subtype_mk (fun y : ↥A => hAU y.property)⟩

private def m781PunctureInclusion (A U : Set m781Y.{u}) (hAU : A ⊆ U) (x : m781Y.{u}) :
    TopCat.of ↥(m781PunctureOn.{u} A x) ⟶ TopCat.of ↥(m781PunctureOn.{u} U x) := by
  let g : ContinuousMap ↥(m781PunctureOn.{u} A x) ↥U :=
    ⟨fun y => ⟨y.val.val, hAU y.val.property⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk
        (fun y : ↥(m781PunctureOn.{u} A x) => hAU y.val.property)⟩
  exact TopCat.ofHom ⟨fun y => ⟨g y, y.property⟩,
    g.continuous_toFun.subtype_mk (fun y : ↥(m781PunctureOn.{u} A x) => y.property)⟩

private def m781InclusionPairMap (A U : Set m781Y.{u}) (hAU : A ⊆ U) (x : m781Y.{u}) :
    m781On.{u} A x ⟶ m781On.{u} U x := by
  have hsq :
      m781PunctureInclusion.{u} A U hAU x ≫
          KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair.actualSubsetInclusion
            ↥U (m781PunctureOn.{u} U x) =
        KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair.actualSubsetInclusion
            ↥A (m781PunctureOn.{u} A x) ≫ m781SubtypeInclusion.{u} A U hAU := by
    apply CategoryTheory.ConcreteCategory.ext_apply
    intro y
    rfl
  refine SSetPair.homMk (TopCat.toSSet.map (m781PunctureInclusion.{u} A U hAU x))
    (TopCat.toSSet.map (m781SubtypeInclusion.{u} A U hAU)) ?_
  change
    TopCat.toSSet.map (m781PunctureInclusion.{u} A U hAU x) ≫
        TopCat.toSSet.map
          (KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair.actualSubsetInclusion
            ↥U (m781PunctureOn.{u} U x)) =
      TopCat.toSSet.map
          (KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair.actualSubsetInclusion
            ↥A (m781PunctureOn.{u} A x)) ≫ TopCat.toSSet.map (m781SubtypeInclusion.{u} A U hAU)
  simpa only [← CategoryTheory.Functor.map_comp] using
    congrArg (fun f => TopCat.toSSet.map f) hsq

private abbrev m781J (A U : Set m781Y.{u}) (hAU : A ⊆ U) (x : m781Y.{u}) :
    m781Q.{u} (m781On.{u} A x) ⟶ m781Q.{u} (m781On.{u} U x) :=
  SSetPair.chainComplexMap (C := ModuleCat.{u} ℚ)
    (m781InclusionPairMap.{u} A U hAU x) m781R.{u}

private theorem m781J_pi (A U : Set m781Y.{u}) (hAU : A ⊆ U) (x : m781Y.{u}) :
    m781Pi.{u} (m781On.{u} A x) ≫ m781J.{u} A U hAU x =
      m781C.{u}.map (m781SubtypeInclusion.{u} A U hAU) ≫ m781Pi.{u} (m781On.{u} U x) := by
  have h :=
    ((SSetPair.chainComplexFunctorπ (ModuleCat.{u} ℚ)).app m781R.{u}).naturality
      (m781InclusionPairMap.{u} A U hAU x)
  change
    m781C.{u}.map (m781SubtypeInclusion.{u} A U hAU) ≫ m781Pi.{u} (m781On.{u} U x) =
      m781Pi.{u} (m781On.{u} A x) ≫ m781J.{u} A U hAU x at h
  exact h.symm

private theorem m781_relative_pi_ext (P : SSetPair.{u})
    {D : ChainComplex (ModuleCat.{u} ℚ) ℕ}
    (f g : m781Q.{u} P ⟶ D) (h : m781Pi.{u} P ≫ f = m781Pi.{u} P ≫ g) : f = g := by
  haveI : Epi (m781Pi.{u} P) := inferInstance
  exact (cancel_epi (m781Pi.{u} P)).mp h

-- Here a,b,c are ACTUAL ambient chain maps, e.g. C.map inclusion/chart.
private theorem m781_normalized_composite
    (P0 P1 P2 : SSetPair.{u})
    (a : P0.right.chainComplex m781R.{u} ⟶ P1.right.chainComplex m781R.{u})
    (b : P1.right.chainComplex m781R.{u} ⟶ P2.right.chainComplex m781R.{u})
    (c : P0.right.chainComplex m781R.{u} ⟶ P2.right.chainComplex m781R.{u})
    (J : m781Q.{u} P0 ⟶ m781Q.{u} P1) (F : m781Q.{u} P1 ⟶ m781Q.{u} P2)
    (I : m781Q.{u} P0 ⟶ m781Q.{u} P2)
    (hJ : m781Pi.{u} P0 ≫ J = a ≫ m781Pi.{u} P1)
    (hF : m781Pi.{u} P1 ≫ F = b ≫ m781Pi.{u} P2)
    (hI : m781Pi.{u} P0 ≫ I = c ≫ m781Pi.{u} P2) (hab : a ≫ b = c) : J ≫ F = I := by
  apply m781_relative_pi_ext.{u} P0
  calc
    m781Pi.{u} P0 ≫ (J ≫ F) = (m781Pi.{u} P0 ≫ J) ≫ F := (Category.assoc _ _ _).symm
    _ = (a ≫ m781Pi.{u} P1) ≫ F := by rw [hJ]
    _ = a ≫ (m781Pi.{u} P1 ≫ F) := Category.assoc _ _ _
    _ = a ≫ (b ≫ m781Pi.{u} P2) := by rw [hF]
    _ = (a ≫ b) ≫ m781Pi.{u} P2 := (Category.assoc _ _ _).symm
    _ = c ≫ m781Pi.{u} P2 := by rw [hab]
    _ = m781Pi.{u} P0 ≫ I := hI.symm

private theorem m781_normalized_triple
    (P0 P1 P2 P3 : SSetPair.{u})
    (a : P0.right.chainComplex m781R.{u} ⟶ P1.right.chainComplex m781R.{u})
    (b : P1.right.chainComplex m781R.{u} ⟶ P2.right.chainComplex m781R.{u})
    (c : P2.right.chainComplex m781R.{u} ⟶ P3.right.chainComplex m781R.{u})
    (d : P0.right.chainComplex m781R.{u} ⟶ P3.right.chainComplex m781R.{u})
    (J : m781Q.{u} P0 ⟶ m781Q.{u} P1) (Phi : m781Q.{u} P1 ⟶ m781Q.{u} P2)
    (FY : m781Q.{u} P2 ⟶ m781Q.{u} P3) (Fe : m781Q.{u} P0 ⟶ m781Q.{u} P3)
    (hJ : m781Pi.{u} P0 ≫ J = a ≫ m781Pi.{u} P1)
    (hPhi : m781Pi.{u} P1 ≫ Phi = b ≫ m781Pi.{u} P2)
    (hFY : m781Pi.{u} P2 ≫ FY = c ≫ m781Pi.{u} P3)
    (hFe : m781Pi.{u} P0 ≫ Fe = d ≫ m781Pi.{u} P3) (habc : a ≫ b ≫ c = d) :
    J ≫ Phi ≫ FY = Fe := by
  have hJPhi : m781Pi.{u} P0 ≫ (J ≫ Phi) = (a ≫ b) ≫ m781Pi.{u} P2 := by
    calc
      m781Pi.{u} P0 ≫ (J ≫ Phi) = (m781Pi.{u} P0 ≫ J) ≫ Phi := (Category.assoc _ _ _).symm
      _ = (a ≫ m781Pi.{u} P1) ≫ Phi := by rw [hJ]
      _ = a ≫ (m781Pi.{u} P1 ≫ Phi) := Category.assoc _ _ _
      _ = a ≫ (b ≫ m781Pi.{u} P2) := by rw [hPhi]
      _ = (a ≫ b) ≫ m781Pi.{u} P2 := (Category.assoc _ _ _).symm
  have hcomp : (a ≫ b) ≫ c = d := by simpa only [Category.assoc] using habc
  simpa only [Category.assoc] using
    (m781_normalized_composite.{u} P0 P2 P3 (a ≫ b) c d (J ≫ Phi) FY Fe
      hJPhi hFY hFe hcomp)


private theorem m781_positive_det_continuousLinearEquiv
    (D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (hdet : 0 < LinearMap.det D.toLinearMap) :
    ∃ A : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3),
      (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) = D ∧
        0 < LinearMap.det A.toLinearEquiv.toLinearMap := by
  have hne : LinearMap.det D.toLinearMap ≠ 0 := ne_of_gt hdet
  let A : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    D.toContinuousLinearEquivOfDetNeZero hne
  have hA :
      (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) = D :=
    ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero D hne
  refine ⟨A, hA, ?_⟩
  have hLinear : A.toLinearEquiv.toLinearMap = D.toLinearMap :=
    congrArg
      (fun T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) =>
        T.toLinearMap)
      hA
  simpa only [hLinear] using hdet
private abbrev m781Origin : m781Y.{u} := ULift.up (0 : m781E)
private abbrev m781H (x : m781Y.{u}) : ModuleCat.{u} ℚ :=
  (m781Q.{u} (m781Point.{u} x)).homology (C := ModuleCat.{u} ℚ) 3
private def m781Tau (x : m781Y.{u}) : TopCat.of m781Y.{u} ⟶ TopCat.of m781Y.{u} :=
  TopCat.ofHom ⟨fun y : m781Y.{u} => ULift.up (x.down + y.down),
    continuous_uliftUp.comp (continuous_const.add continuous_uliftDown)⟩

/-- Actual singular pair map for a literal continuous map preserving the left subset. -/
private def m781GPair
    (X Z : Type u) [TopologicalSpace X] [TopologicalSpace Z]
    (A : Set X) (B : Set Z) (f : ContinuousMap X Z) (hf : Set.MapsTo f A B) :
    actualSingularPair X A ⟶ actualSingularPair Z B := by
  let l : TopCat.of ↥A ⟶ TopCat.of ↥B :=
    TopCat.ofHom ⟨fun a => ⟨f a.val, hf a.property⟩,
      (f.continuous_toFun.comp continuous_subtype_val).subtype_mk
        (fun a : ↥A => hf a.property)⟩
  have hsq : l ≫ actualSubsetInclusion Z B =
      actualSubsetInclusion X A ≫ TopCat.ofHom f := by
    ext a
    rfl
  refine SSetPair.homMk (TopCat.toSSet.map l) (TopCat.toSSet.map (TopCat.ofHom f)) ?_
  change TopCat.toSSet.map l ≫ TopCat.toSSet.map (actualSubsetInclusion Z B) =
    TopCat.toSSet.map (actualSubsetInclusion X A) ≫ TopCat.toSSet.map (TopCat.ofHom f)
  simpa only [← CategoryTheory.Functor.map_comp] using
    congrArg (fun g => TopCat.toSSet.map g) hsq

private abbrev m781GChain
    (X Z : Type u) [TopologicalSpace X] [TopologicalSpace Z]
    (A : Set X) (B : Set Z) (f : ContinuousMap X Z) (hf : Set.MapsTo f A B) :
    m781Q.{u} (actualSingularPair X A) ⟶ m781Q.{u} (actualSingularPair Z B) :=
  SSetPair.chainComplexMap (C := ModuleCat.{u} ℚ) (m781GPair.{u} X Z A B f hf) m781R.{u}

private theorem m781GChain_pi
    (X Z : Type u) [TopologicalSpace X] [TopologicalSpace Z]
    (A : Set X) (B : Set Z) (f : ContinuousMap X Z) (hf : Set.MapsTo f A B) :
    m781Pi.{u} (actualSingularPair X A) ≫ m781GChain.{u} X Z A B f hf =
      m781C.{u}.map (TopCat.ofHom f) ≫ m781Pi.{u} (actualSingularPair Z B) := by
  have h := ((SSetPair.chainComplexFunctorπ (ModuleCat.{u} ℚ)).app m781R.{u}).naturality
    (m781GPair.{u} X Z A B f hf)
  change m781C.{u}.map (TopCat.ofHom f) ≫ m781Pi.{u} (actualSingularPair Z B) =
    m781Pi.{u} (actualSingularPair X A) ≫ m781GChain.{u} X Z A B f hf at h
  exact h.symm

private def m781Affine (A : m781E ≃L[ℝ] m781E) (x y : m781Y.{u}) :
    ContinuousMap m781Y.{u} m781Y.{u} :=
  ⟨fun z => ULift.up (y.down + A (z.down - x.down)),
    continuous_uliftUp.comp (continuous_const.add
      (A.continuous.comp (continuous_uliftDown.sub continuous_const)))⟩

private theorem m781Affine_ne (A : m781E ≃L[ℝ] m781E)
    (x y z : m781Y.{u}) (hz : z ≠ x) : m781Affine.{u} A x y z ≠ y := by
  intro he
  apply hz
  apply ULift.ext
  have h : y.down + A (z.down - x.down) = y.down + 0 := by
    have heDown := congrArg ULift.down he
    change y.down + A (z.down - x.down) = y.down at heDown
    simpa only [add_zero] using heDown
  have hA : A (z.down - x.down) = A 0 := by
    simpa only [map_zero] using add_left_cancel h
  exact sub_eq_zero.mp (A.injective hA)

private abbrev m781L (A : m781E ≃L[ℝ] m781E) (x y : m781Y.{u}) :
    m781Q.{u} (m781Point.{u} x) ⟶ m781Q.{u} (m781Point.{u} y) :=
  m781GChain.{u} m781Y.{u} m781Y.{u} (Set.ofPred (fun z : m781Y.{u} => z ≠ x))
    (Set.ofPred (fun z : m781Y.{u} => z ≠ y)) (m781Affine.{u} A x y)
      (by intro z hz; exact m781Affine_ne.{u} A x y z hz)

private theorem m781L_pi (A : m781E ≃L[ℝ] m781E) (x y : m781Y.{u}) :
    m781Pi.{u} (m781Point.{u} x) ≫ m781L.{u} A x y =
      m781C.{u}.map (TopCat.ofHom (m781Affine.{u} A x y)) ≫ m781Pi.{u} (m781Point.{u} y) :=
  m781GChain_pi.{u} m781Y.{u} m781Y.{u} _ _ _ _

/-- Positive linear action at the origin, translated through the SAME selected T. -/
private theorem m781_affine_preserves_field
    (g0 : m781H.{u} m781Origin.{u})
    (T : ∀ x : m781Y.{u}, (m781Q.{u} (m781Point.{u} m781Origin.{u}) ⟶ m781Q.{u} (m781Point.{u} x)))
    (hT : ∀ x : m781Y.{u}, m781Pi.{u} (m781Point.{u} m781Origin.{u}) ≫ T x =
      m781C.{u}.map (m781Tau.{u} x) ≫ m781Pi.{u} (m781Point.{u} x))
    (A : m781E ≃L[ℝ] m781E) (hdet : 0 < LinearMap.det A.toLinearEquiv.toLinearMap)
    (x y : m781Y.{u}) :
    (HomologicalComplex.homologyMap (m781L.{u} A x y) 3).hom
        ((HomologicalComplex.homologyMap (T x) 3).hom g0) =
      (HomologicalComplex.homologyMap (T y) 3).hom g0 := by
  obtain ⟨FA, hFApi, hFA3⟩ :=
    KnotHolonomy.ProofExecution20261021.Task0304ActualPositiveLinearPointH3.actual_positive_linear_point_h3.{u}
      A hdet
  let a : TopCat.of m781Y.{u} ⟶ TopCat.of m781Y.{u} := TopCat.ofHom
    ⟨fun z : m781Y.{u} => ULift.up (A z.down),
      continuous_uliftUp.comp (A.continuous.comp continuous_uliftDown)⟩
  have haff : m781Tau.{u} x ≫ TopCat.ofHom (m781Affine.{u} A x y) = a ≫ m781Tau.{u} y := by
    apply CategoryTheory.ConcreteCategory.ext_apply
    intro z
    apply ULift.ext
    change y.down + A ((x.down + z.down) - x.down) = y.down + A z.down
    rw [add_sub_cancel_left]
  have hChain : T x ≫ m781L.{u} A x y = FA ≫ T y := by
    apply m781_relative_pi_ext.{u} (m781Point.{u} m781Origin.{u})
    calc
      m781Pi.{u} (m781Point.{u} m781Origin.{u}) ≫ (T x ≫ m781L.{u} A x y) =
          (m781Pi.{u} (m781Point.{u} m781Origin.{u}) ≫ T x) ≫ m781L.{u} A x y :=
            (Category.assoc _ _ _).symm
      _ = (m781C.{u}.map (m781Tau.{u} x) ≫ m781Pi.{u} (m781Point.{u} x)) ≫ m781L.{u} A x y :=
        congrArg (fun f => f ≫ m781L.{u} A x y) (hT x)
      _ = m781C.{u}.map (m781Tau.{u} x) ≫
          (m781C.{u}.map (TopCat.ofHom (m781Affine.{u} A x y)) ≫ m781Pi.{u} (m781Point.{u} y)) := by
            rw [Category.assoc, m781L_pi.{u}]
      _ = m781C.{u}.map (m781Tau.{u} x ≫ TopCat.ofHom (m781Affine.{u} A x y)) ≫
          m781Pi.{u} (m781Point.{u} y) := by
            rw [CategoryTheory.Functor.map_comp, Category.assoc]
      _ = m781C.{u}.map (a ≫ m781Tau.{u} y) ≫ m781Pi.{u} (m781Point.{u} y) :=
        congrArg (fun f => m781C.{u}.map f ≫ m781Pi.{u} (m781Point.{u} y)) haff
      _ = m781C.{u}.map a ≫ (m781C.{u}.map (m781Tau.{u} y) ≫ m781Pi.{u} (m781Point.{u} y)) := by
        rw [CategoryTheory.Functor.map_comp, Category.assoc]
      _ = m781C.{u}.map a ≫ (m781Pi.{u} (m781Point.{u} m781Origin.{u}) ≫ T y) :=
        congrArg (fun f => m781C.{u}.map a ≫ f) (hT y).symm
      _ = (m781C.{u}.map a ≫ m781Pi.{u} (m781Point.{u} m781Origin.{u})) ≫ T y :=
        (Category.assoc _ _ _).symm
      _ = (m781Pi.{u} (m781Point.{u} m781Origin.{u}) ≫ FA) ≫ T y :=
        congrArg (fun f => f ≫ T y) hFApi.symm
      _ = m781Pi.{u} (m781Point.{u} m781Origin.{u}) ≫ (FA ≫ T y) := Category.assoc _ _ _
  have hH : HomologicalComplex.homologyMap (T x) 3 ≫
      HomologicalComplex.homologyMap (m781L.{u} A x y) 3 =
        HomologicalComplex.homologyMap (T y) 3 := by
    simpa only [HomologicalComplex.homologyMap_comp, hFA3, Category.id_comp] using
      congrArg (fun f : m781Q.{u} (m781Point.{u} m781Origin.{u}) ⟶ m781Q.{u} (m781Point.{u} y) =>
        HomologicalComplex.homologyMap f 3) hChain
  exact congrArg (fun f : m781H.{u} m781Origin.{u} ⟶ m781H.{u} y => f.hom g0) hH

private def m781ChartImage (e : OpenPartialHomeomorph m781Y.{u} m781Y.{u})
    (x : m781Y.{u}) : Set m781Y.{u} :=
  (fun a : ↥e.source => (e.toHomeomorphSourceTarget a).val) ''
    Set.ofPred (fun a : ↥e.source => a.val ∈ ({x} : Set m781Y.{u}))
private abbrev m781TargetOn (e : OpenPartialHomeomorph m781Y.{u} m781Y.{u})
    (J : Set m781Y.{u}) : SSetPair.{u} :=
  actualSingularPair ↥e.target (Set.ofPred (fun y : ↥e.target => y.val ∉ J))
private abbrev m781Support (J : Set m781Y.{u}) : SSetPair.{u} :=
  actualSingularPair m781Y.{u} Jᶜ
private def m781Chart (e : OpenPartialHomeomorph m781Y.{u} m781Y.{u}) :
    TopCat.of ↥e.source ⟶ TopCat.of ↥e.target :=
  TopCat.ofHom ⟨e.toHomeomorphSourceTarget, e.toHomeomorphSourceTarget.continuous⟩

/-- A dependent whole packet, permitting singleton equality transport of every
map, quotient, homology object and triangle at once. This is not an input. -/
private abbrev m781Packet (e : OpenPartialHomeomorph m781Y.{u} m781Y.{u})
    (x : m781Y.{u}) (J : Set m781Y.{u}) : Prop :=
  ∃ (FX : m781Q.{u} (m781On.{u} e.source x) ⟶ m781Q.{u} (m781Point.{u} x))
    (FY : m781Q.{u} (m781TargetOn.{u} e J) ⟶ m781Q.{u} (m781Support.{u} J))
    (Phi : m781Q.{u} (m781On.{u} e.source x) ≅ m781Q.{u} (m781TargetOn.{u} e J)),
    m781Pi.{u} (m781On.{u} e.source x) ≫ FX =
      m781C.{u}.map (m781AmbientInclusion.{u} e.source) ≫ m781Pi.{u} (m781Point.{u} x) ∧
    m781Pi.{u} (m781TargetOn.{u} e J) ≫ FY =
      m781C.{u}.map (m781AmbientInclusion.{u} e.target) ≫ m781Pi.{u} (m781Support.{u} J) ∧
    m781Pi.{u} (m781On.{u} e.source x) ≫ Phi.hom =
      m781C.{u}.map (m781Chart.{u} e) ≫ m781Pi.{u} (m781TargetOn.{u} e J) ∧
    IsIso (HomologicalComplex.homologyMap FX 3) ∧
    IsIso (HomologicalComplex.homologyMap FY 3) ∧
    ∃ chi : m781H.{u} x ≅ (m781Q.{u} (m781Support.{u} J)).homology (C := ModuleCat.{u} ℚ) 3,
      HomologicalComplex.homologyMap FX 3 ≫ chi.hom =
        HomologicalComplex.homologyMap Phi.hom 3 ≫ HomologicalComplex.homologyMap FY 3

private theorem m781_singleton_chart_packet
    (e : OpenPartialHomeomorph m781Y.{u} m781Y.{u}) (x : m781Y.{u})
    (hx : x ∈ e.source) : m781Packet.{u} e x ({e x} : Set m781Y.{u}) := by
  have hK : IsCompact ({x} : Set m781Y.{u}) := isCompact_singleton
  have hKU : ({x} : Set m781Y.{u}) ⊆ e.source := by
    intro y hy
    have hyx : y = x := Set.mem_singleton_iff.mp hy
    subst y
    exact hx
  obtain ⟨hImage, hCompact, hSubset, FX, FY, Phi, hFX, hFY, hPhi,
    hIsoX, hIsoY, chi, hTriangle, hBall⟩ :=
    KnotHolonomy.ProofExecution20261021.Task0304ActualChartCompactSupportTransport.actual_chart_compact_support_transport.{u}
      m781Y.{u} e ({x} : Set m781Y.{u}) hK hKU
  have hJ : m781ChartImage.{u} e x = ({e x} : Set m781Y.{u}) := by
    calc
      m781ChartImage.{u} e x = e '' ({x} : Set m781Y.{u}) := hImage
      _ = {e x} := Set.image_singleton
  have hPacket : m781Packet.{u} e x (m781ChartImage.{u} e x) :=
    ⟨FX, FY, Phi, hFX, hFY, hPhi, hIsoX, hIsoY, chi, hTriangle⟩
  rw [hJ] at hPacket
  exact hPacket

/-- Actual small-ball comparison and quotient uniqueness identify the whole-chart
comparison with the affine tangent map, then the origin normalization fixes mu. -/
private theorem m781_chart_preserves_field
    (g0 : m781H.{u} m781Origin.{u})
    (T : ∀ x : m781Y.{u}, (m781Q.{u} (m781Point.{u} m781Origin.{u}) ⟶ m781Q.{u} (m781Point.{u} x)))
    (hT : ∀ x : m781Y.{u}, m781Pi.{u} (m781Point.{u} m781Origin.{u}) ≫ T x =
      m781C.{u}.map (m781Tau.{u} x) ≫ m781Pi.{u} (m781Point.{u} x))
    (e : OpenPartialHomeomorph m781Y.{u} m781Y.{u}) (x : m781Y.{u})
    (hx : x ∈ e.source)
    (hC1 : ContDiffAt ℝ 1 (fun z : m781E => (e (ULift.up z)).down) x.down)
    (hdet : 0 < LinearMap.det
      (fderiv ℝ (fun z : m781E => (e (ULift.up z)).down) x.down).toLinearMap) :
    ∃ (FX : m781Q.{u} (m781On.{u} e.source x) ⟶ m781Q.{u} (m781Point.{u} x))
      (FY : m781Q.{u} (m781On.{u} e.target (e x)) ⟶ m781Q.{u} (m781Point.{u} (e x)))
      (Phi : m781Q.{u} (m781On.{u} e.source x) ≅ m781Q.{u} (m781On.{u} e.target (e x))),
      m781Pi.{u} (m781On.{u} e.source x) ≫ FX =
        m781C.{u}.map (m781AmbientInclusion.{u} e.source) ≫ m781Pi.{u} (m781Point.{u} x) ∧
      m781Pi.{u} (m781On.{u} e.target (e x)) ≫ FY =
        m781C.{u}.map (m781AmbientInclusion.{u} e.target) ≫ m781Pi.{u} (m781Point.{u} (e x)) ∧
      m781Pi.{u} (m781On.{u} e.source x) ≫ Phi.hom =
        m781C.{u}.map (m781Chart.{u} e) ≫ m781Pi.{u} (m781On.{u} e.target (e x)) ∧
      IsIso (HomologicalComplex.homologyMap FX 3) ∧
      IsIso (HomologicalComplex.homologyMap FY 3) ∧
      ∃ chi : m781H.{u} x ≅ m781H.{u} (e x),
        HomologicalComplex.homologyMap FX 3 ≫ chi.hom =
          HomologicalComplex.homologyMap Phi.hom 3 ≫ HomologicalComplex.homologyMap FY 3 ∧
        chi.hom.hom ((HomologicalComplex.homologyMap (T x) 3).hom g0) =
          (HomologicalComplex.homologyMap (T (e x)) 3).hom g0 := by
  obtain ⟨A, hA, hAdet⟩ := m781_positive_det_continuousLinearEquiv _ hdet
  obtain ⟨r, hr, hB, Fe, FL, hFe, hFL, hCompare⟩ :=
    KnotHolonomy.ProofExecution20261021.Task0304ActualLocalDerivativePointH3.actual_local_derivative_point_h3_comparison.{u}
      e x hx A hC1 hA
  let B : Set m781Y.{u} := Set.ofPred (fun y : m781Y.{u} => dist y.down x.down < r)
  have hBopen : IsOpen B :=
    isOpen_lt (continuous_uliftDown.dist continuous_const) continuous_const
  have hxB : x ∈ B := by
    change dist x.down x.down < r
    simpa only [dist_self] using hr
  obtain ⟨I, hIpi, hI3⟩ := m781_ball_to_point_I.{u} B hBopen x hxB
  obtain ⟨FX, FY, Phi, hFX, hFY, hPhi, hFX3, hFY3, chi, hTriangle⟩ :=
    m781_singleton_chart_packet.{u} e x hx
  let Jmap := m781J.{u} B e.source hB x
  let iB := m781AmbientInclusion.{u} B
  let jB := m781SubtypeInclusion.{u} B e.source hB
  let fE : TopCat.of ↥B ⟶ TopCat.of m781Y.{u} := TopCat.ofHom
    ⟨fun y : ↥B => e y.val,
      e.continuousOn.comp_continuous continuous_subtype_val (fun y => hB y.property)⟩
  have hJpi : m781Pi.{u} (m781On.{u} B x) ≫ Jmap =
      m781C.{u}.map jB ≫ m781Pi.{u} (m781On.{u} e.source x) := m781J_pi.{u} B e.source hB x
  have hTopX : jB ≫ m781AmbientInclusion.{u} e.source = iB := by
    ext y
    rfl
  have hTopE : jB ≫ m781Chart.{u} e ≫ m781AmbientInclusion.{u} e.target = fE := by
    ext y
    rfl
  have hAmbientX : m781C.{u}.map jB ≫ m781C.{u}.map (m781AmbientInclusion.{u} e.source) =
      m781C.{u}.map iB := by
    simpa only [CategoryTheory.Functor.map_comp] using congrArg (fun f => m781C.{u}.map f) hTopX
  have hAmbientE : m781C.{u}.map jB ≫ m781C.{u}.map (m781Chart.{u} e) ≫
      m781C.{u}.map (m781AmbientInclusion.{u} e.target) = m781C.{u}.map fE := by
    simpa only [CategoryTheory.Functor.map_comp] using congrArg (fun f => m781C.{u}.map f) hTopE
  have hJI : Jmap ≫ FX = I :=
    m781_normalized_composite.{u} (m781On.{u} B x) (m781On.{u} e.source x) (m781Point.{u} x)
      (m781C.{u}.map jB) (m781C.{u}.map (m781AmbientInclusion.{u} e.source)) (m781C.{u}.map iB)
      Jmap FX I hJpi hFX hIpi hAmbientX
  have hJFe : Jmap ≫ Phi.hom ≫ FY = Fe :=
    m781_normalized_triple.{u} (m781On.{u} B x) (m781On.{u} e.source x)
      (m781On.{u} e.target (e x)) (m781Point.{u} (e x))
      (m781C.{u}.map jB) (m781C.{u}.map (m781Chart.{u} e))
      (m781C.{u}.map (m781AmbientInclusion.{u} e.target)) (m781C.{u}.map fE)
      Jmap Phi.hom FY Fe hJpi hPhi hFY hFe hAmbientE
  have hFLpi : m781Pi.{u} (m781On.{u} B x) ≫ FL =
      m781C.{u}.map (iB ≫ TopCat.ofHom (m781Affine.{u} A x (e x))) ≫
        m781Pi.{u} (m781Point.{u} (e x)) := hFL
  have hIL : I ≫ m781L.{u} A x (e x) = FL :=
    m781_normalized_composite.{u} (m781On.{u} B x) (m781Point.{u} x) (m781Point.{u} (e x))
      (m781C.{u}.map iB) (m781C.{u}.map (TopCat.ofHom (m781Affine.{u} A x (e x))))
      (m781C.{u}.map (iB ≫ TopCat.ofHom (m781Affine.{u} A x (e x))))
      I (m781L.{u} A x (e x)) FL hIpi (m781L_pi.{u} A x (e x)) hFLpi
        (CategoryTheory.Functor.map_comp _ _ _).symm
  have hJI3 : HomologicalComplex.homologyMap Jmap 3 ≫
      HomologicalComplex.homologyMap FX 3 = HomologicalComplex.homologyMap I 3 := by
    simpa only [HomologicalComplex.homologyMap_comp] using
      congrArg (fun f : m781Q.{u} (m781On.{u} B x) ⟶ m781Q.{u} (m781Point.{u} x) =>
        HomologicalComplex.homologyMap f 3) hJI
  have hJFe3 : HomologicalComplex.homologyMap Jmap 3 ≫
      HomologicalComplex.homologyMap Phi.hom 3 ≫ HomologicalComplex.homologyMap FY 3 =
        HomologicalComplex.homologyMap Fe 3 := by
    simpa only [HomologicalComplex.homologyMap_comp] using
      congrArg (fun f : m781Q.{u} (m781On.{u} B x) ⟶ m781Q.{u} (m781Point.{u} (e x)) =>
        HomologicalComplex.homologyMap f 3) hJFe
  have hIL3 : HomologicalComplex.homologyMap I 3 ≫
      HomologicalComplex.homologyMap (m781L.{u} A x (e x)) 3 =
        HomologicalComplex.homologyMap FL 3 := by
    simpa only [HomologicalComplex.homologyMap_comp] using
      congrArg (fun f : m781Q.{u} (m781On.{u} B x) ⟶ m781Q.{u} (m781Point.{u} (e x)) =>
        HomologicalComplex.homologyMap f 3) hIL
  have hEq : HomologicalComplex.homologyMap I 3 ≫ chi.hom =
      HomologicalComplex.homologyMap I 3 ≫
        HomologicalComplex.homologyMap (m781L.{u} A x (e x)) 3 := by
    calc
      HomologicalComplex.homologyMap I 3 ≫ chi.hom =
          (HomologicalComplex.homologyMap Jmap 3 ≫ HomologicalComplex.homologyMap FX 3) ≫
            chi.hom := congrArg (fun f => f ≫ chi.hom) hJI3.symm
      _ = HomologicalComplex.homologyMap Jmap 3 ≫
          (HomologicalComplex.homologyMap FX 3 ≫ chi.hom) := Category.assoc _ _ _
      _ = HomologicalComplex.homologyMap Jmap 3 ≫
          (HomologicalComplex.homologyMap Phi.hom 3 ≫ HomologicalComplex.homologyMap FY 3) :=
            congrArg (fun f => HomologicalComplex.homologyMap Jmap 3 ≫ f) hTriangle
      _ = HomologicalComplex.homologyMap Fe 3 := hJFe3
      _ = HomologicalComplex.homologyMap FL 3 := hCompare
      _ = HomologicalComplex.homologyMap I 3 ≫
          HomologicalComplex.homologyMap (m781L.{u} A x (e x)) 3 := hIL3.symm
  letI : IsIso (HomologicalComplex.homologyMap I 3) := hI3
  have hChi : chi.hom = HomologicalComplex.homologyMap (m781L.{u} A x (e x)) 3 :=
    (cancel_epi (HomologicalComplex.homologyMap I 3)).1 hEq
  refine ⟨FX, FY, Phi, hFX, hFY, hPhi, hFX3, hFY3, chi, hTriangle, ?_⟩
  rw [hChi]
  exact m781_affine_preserves_field.{u} g0 T hT A hAdet x (e x)

/-- The SAME origin generator and translation field, with the actual normalized
local-chart comparison fixing it for every positive C1 coordinate change. -/
theorem actual_positive_chart_point_h3_field :
let E := EuclideanSpace ℝ (Fin 3)
let Y : Type u := ULift.{u} E
let R : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
let C : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℚ) ℕ :=
  (singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj R
let origin : Y := ULift.up (0 : E)
let P : Y → SSetPair.{u} := fun x =>
  KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair.actualSingularPair
    Y (Set.ofPred (fun y : Y => y ≠ x))
let Q : Y → ChainComplex (ModuleCat.{u} ℚ) ℕ := fun x =>
  (P x).chainComplex (C := ModuleCat.{u} ℚ) R
let H : Y → ModuleCat.{u} ℚ := fun x =>
  (Q x).homology (C := ModuleCat.{u} ℚ) 3
let tau : Y → (TopCat.of Y ⟶ TopCat.of Y) := fun x =>
  TopCat.ofHom
    ⟨fun y : Y => ULift.up (x.down + y.down),
      continuous_uliftUp.comp (continuous_const.add continuous_uliftDown)⟩
∃ g0 : H origin,
  g0 ≠ 0 ∧ (∀ z : H origin, ∃ a : ℚ, z = a • g0) ∧
  ∃ T : ∀ x : Y, (Q origin ⟶ Q x),
    (∀ x : Y,
      (P origin).chainComplexπ (C := ModuleCat.{u} ℚ) R ≫ T x =
        C.map (tau x) ≫ (P x).chainComplexπ (C := ModuleCat.{u} ℚ) R) ∧
    (∀ x : Y, IsIso (HomologicalComplex.homologyMap (T x) 3)) ∧
    let mu : ∀ x : Y, H x := fun x =>
      (HomologicalComplex.homologyMap (T x) 3).hom g0
    (∀ x : Y, mu x ≠ 0) ∧
    (∀ (x : Y) (z : H x), ∃ a : ℚ, z = a • mu x) ∧
  ∀ (e : OpenPartialHomeomorph Y Y) (x : Y), x ∈ e.source →
    let F : E → E := fun z => (e (ULift.up z)).down
    ContDiffAt ℝ 1 F x.down →
    0 < LinearMap.det (fderiv ℝ F x.down).toLinearMap →
    let U : Set Y := e.source
    let V : Set Y := e.target
    let h : ↥U ≃ₜ ↥V := e.toHomeomorphSourceTarget
    let PU :=
      KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair.actualSingularPair
        ↥U (Set.ofPred (fun a : ↥U => a.val ≠ x))
    let PV :=
      KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair.actualSingularPair
        ↥V (Set.ofPred (fun b : ↥V => b.val ≠ e x))
    let iU : TopCat.of ↥U ⟶ TopCat.of Y := TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩
    let iV : TopCat.of ↥V ⟶ TopCat.of Y := TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩
    let chart : TopCat.of ↥U ⟶ TopCat.of ↥V := TopCat.ofHom ⟨h,h.continuous⟩
    ∃ (FX : PU.chainComplex (C := ModuleCat.{u} ℚ) R ⟶ Q x)
      (FY : PV.chainComplex (C := ModuleCat.{u} ℚ) R ⟶ Q (e x))
      (Phi : PU.chainComplex (C := ModuleCat.{u} ℚ) R ≅
        PV.chainComplex (C := ModuleCat.{u} ℚ) R),
      PU.chainComplexπ (C := ModuleCat.{u} ℚ) R ≫ FX =
        C.map iU ≫ (P x).chainComplexπ (C := ModuleCat.{u} ℚ) R ∧
      PV.chainComplexπ (C := ModuleCat.{u} ℚ) R ≫ FY =
        C.map iV ≫ (P (e x)).chainComplexπ (C := ModuleCat.{u} ℚ) R ∧
      PU.chainComplexπ (C := ModuleCat.{u} ℚ) R ≫ Phi.hom =
        C.map chart ≫ PV.chainComplexπ (C := ModuleCat.{u} ℚ) R ∧
      IsIso (HomologicalComplex.homologyMap FX 3) ∧
      IsIso (HomologicalComplex.homologyMap FY 3) ∧
      ∃ chi : H x ≅ H (e x),
        HomologicalComplex.homologyMap FX 3 ≫ chi.hom =
          HomologicalComplex.homologyMap Phi.hom 3 ≫ HomologicalComplex.homologyMap FY 3 ∧
        chi.hom.hom (mu x) = mu (e x)
:= by
  classical
  obtain ⟨g0, hg0, hspan0, T, hT, hT3, hNZ, hSpan⟩ :=
    KnotHolonomy.ProofExecution20261021.Task0304ActualEuclideanPointH3Generator.actual_euclidean_point_h3_generator_translation_field.{u}
  refine ⟨g0, hg0, hspan0, T, hT, hT3, hNZ, hSpan, ?_⟩
  intro e x hx
  dsimp only
  intro hC1 hdet
  exact m781_chart_preserves_field.{u} g0 T hT e x hx hC1 hdet

end KnotHolonomy.ProofExecution20261021.Task0304ActualPositiveChartPointH3Field
