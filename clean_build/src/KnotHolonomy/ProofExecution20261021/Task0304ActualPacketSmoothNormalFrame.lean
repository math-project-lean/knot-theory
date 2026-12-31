import KnotHolonomy.ProofExecution20261021.Task0304ActualPacketSmoothNormalSection

/-!
SOURCE ONLY: original-P SAME-witness smooth normal two-field consumer.
The actual M387 theorem is called once and its entire old16272 payload retained.
The SAME sInfinity and SAME intrinsic quarterTurn supply tInfinity=J(sInfinity).
Private helpers use actual smooth local frames and a locally constant sign,
not a J-smoothness/globalframe/desiredprovider premise. Positive pointwise ON
bases consume the SAME oN and existing positive-basis rankOne law.
The g-zero characterization remains about SAME s0. It is not moved to sInfinity.
No germ/W/unitball/Gauss/core/03.06 completion is asserted. Native/printer awaits
Root model gate, module registration and exact actual strict parent binding.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u
open Set Function CategoryTheory AlgebraicTopology unitInterval Module InnerProductSpace
open scoped Manifold ContDiff _root_.Topology InnerProductSpace RealInnerProductSpace

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualPacketSmoothNormalFrame

open KnotHolonomy.Unknotting
open KnotHolonomy.Geometry
open SurfaceLocalGeometry
open KnotHolonomy.Handoff20261011.ClassicalGenusComparison
open KnotHolonomy.Handoff20261011.TargetConvention
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open Task0304BallSafeDependentPacket
open Task0304BallSafeNormalTransitions
open Task0304ActualGeometricPathAvoidance
open Task0304ActualLocalMeridianFunctional
open Task0304ActualProductBallMeridianIso
open Task0304ActualWholeOverlapRelativeAgreement
open Task0304ActualGlobalMeridianFunctional
open Task0304ActualGlobalMeridianMonodromy
open Task0304ActualConvexMeridianCocycle
open Task0304ActualCechPartitionCircle
open Task0304ActualCircleCharacterRealization
open Task0304ActualPacketCircleMeridianMap
open Task0304ActualSameCirclePatchLog
open Task0304ActualCutoffCircleHomotopy
open Task0304ActualPacketNormalPlanes
open Task0304ActualNormalTotalSpace
open KnotHolonomy.Topology.CircleFundamentalGroup
open KnotHolonomy.Topology.ComplexLinearLocalWinding
open KnotHolonomy.Handoff20261011.IntegralHurewiczBackward
open KnotHolonomy.Handoff20261011.IntegralHurewiczEquiv
open Task0304BallSafePositiveNormalCircle
open KnotHolonomy.Topology.FourPuncturedPlaneSinglePoint
open KnotHolonomy.Unknotting.SphereChart
open Task0304ActualSmoothNormalProjector

section FixedFibre

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem frame_inner (A : Plane →L[ℝ] E) (hA : Isometry A)
    (x y : Plane) : ⟪A x, A y⟫_ℝ = ⟪x, y⟫_ℝ := by
  let B : Plane →ₗᵢ[ℝ] E := A.toLinearMap.toLinearIsometry hA
  exact B.inner_map_map x y

/-- An actual range member has the two actual A-frame coordinates. -/
private theorem frame_vector_coordinates (A : Plane →L[ℝ] E) (hA : Isometry A)
    (w : E) (hw : w ∈ A.toLinearMap.range) :
    w = ⟪A normalVector, w⟫_ℝ • A normalVector +
      ⟪A tangentVector, w⟫_ℝ • A tangentVector := by
  rcases hw with ⟨z, rfl⟩
  have h0 : ⟪A normalVector, A z⟫_ℝ = z 0 := by
    rw [frame_inner A hA]
    simp [normalVector, EuclideanSpace.inner_single_left]
  have h1 : ⟪A tangentVector, A z⟫_ℝ = z 1 := by
    rw [frame_inner A hA]
    simp [tangentVector, EuclideanSpace.inner_single_left]
  calc
    A z = A (z 0 • normalVector + z 1 • tangentVector) :=
      congrArg A (vector_eq_coordinates z)
    _ = z 0 • A normalVector + z 1 • A tangentVector := by
      simp only [map_add, map_smul]
    _ = ⟪A normalVector, A z⟫_ℝ • A normalVector +
        ⟪A tangentVector, A z⟫_ℝ • A tangentVector := by rw [h0, h1]

/-- The fixed-fibre coefficient is a sign and gives both basis-vector identities. -/
private theorem quarterTurn_frame_basis
    (A : Plane →L[ℝ] E) (hA : Isometry A)
    (N : Submodule ℝ E) (hArange : A.toLinearMap.range = N)
    (J : E →L[ℝ] E) (hJrange : J.toLinearMap.range = N)
    (hskew : ∀ x y : E, ⟪x, J y⟫_ℝ = -⟪J x, y⟫_ℝ)
    (hnorm : ∀ w : E, w ∈ N → ‖J w‖ = ‖w‖) :
    let a : ℝ := ⟪A tangentVector, J (A normalVector)⟫_ℝ
    (a = 1 ∨ a = -1) ∧ a ∈ ({1, -1} : Set ℝ) ∧
      J (A normalVector) = a • A tangentVector ∧
      J (A tangentVector) = -a • A normalVector := by
  let u : E := A normalVector
  let v : E := A tangentVector
  let a : ℝ := ⟪v, J u⟫_ℝ
  change (a = 1 ∨ a = -1) ∧ a ∈ ({1, -1} : Set ℝ) ∧
    J u = a • v ∧ J v = -a • u
  have huu : ⟪u, u⟫_ℝ = 1 := by
    change ⟪A normalVector, A normalVector⟫_ℝ = 1
    rw [frame_inner A hA]
    simp [normalVector, EuclideanSpace.inner_single_left]
  have hvv : ⟪v, v⟫_ℝ = 1 := by
    change ⟪A tangentVector, A tangentVector⟫_ℝ = 1
    rw [frame_inner A hA]
    simp [tangentVector, EuclideanSpace.inner_single_left]
  have hu : u ∈ N := by
    rw [← hArange]
    exact ⟨normalVector, rfl⟩
  have hdiag (x : E) : ⟪x, J x⟫_ℝ = 0 := by
    have hs := hskew x x
    have hc : ⟪J x, x⟫_ℝ = ⟪x, J x⟫_ℝ := real_inner_comm x (J x)
    rw [hc] at hs
    linarith
  have hJuA : J u ∈ A.toLinearMap.range := by
    rw [hArange, ← hJrange]
    exact ⟨u, rfl⟩
  have hJvA : J v ∈ A.toLinearMap.range := by
    rw [hArange, ← hJrange]
    exact ⟨v, rfl⟩
  have hJu : J u = a • v := by
    have h := frame_vector_coordinates A hA (J u) hJuA
    change J u = ⟪u, J u⟫_ℝ • u + a • v at h
    simpa only [hdiag u, zero_smul, zero_add] using h
  have hJu_inner : ⟪J u, J u⟫_ℝ = 1 := by
    calc
      ⟪J u, J u⟫_ℝ = ‖J u‖ ^ 2 := real_inner_self_eq_norm_sq (J u)
      _ = ‖u‖ ^ 2 := congrArg (fun r : ℝ => r ^ 2) (hnorm u hu)
      _ = ⟪u, u⟫_ℝ := (real_inner_self_eq_norm_sq u).symm
      _ = 1 := huu
  have haa : a * a = 1 := by
    calc
      a * a = ⟪a • v, a • v⟫_ℝ := by
        simp only [real_inner_smul_left, real_inner_smul_right, hvv, mul_one]
      _ = ⟪J u, J u⟫_ℝ := congrArg₂ (inner ℝ) hJu.symm hJu.symm
      _ = 1 := hJu_inner
  have ha : a = 1 ∨ a = -1 := by
    have hp : (a - 1) * (a + 1) = 0 := by nlinarith [haa]
    rcases mul_eq_zero.mp hp with hp | hp
    · left
      linarith
    · right
      linarith
  have hcoef : ⟪u, J v⟫_ℝ = -a := by
    calc
      ⟪u, J v⟫_ℝ = -⟪J u, v⟫_ℝ := hskew u v
      _ = -⟪a • v, v⟫_ℝ := congrArg (fun z : E => -⟪z, v⟫_ℝ) hJu
      _ = -a := by rw [real_inner_smul_left, hvv, mul_one]
  have hJv : J v = -a • u := by
    have h := frame_vector_coordinates A hA (J v) hJvA
    change J v = ⟪u, J v⟫_ℝ • u + ⟪v, J v⟫_ℝ • v at h
    simpa only [hcoef, hdiag v, zero_smul, add_zero] using h
  have hmem : a ∈ ({1, -1} : Set ℝ) := by
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using ha
  exact ⟨ha, hmem, hJu, hJv⟩

/-- Stable integration header: actual normal-plane J in the actual A-frame. -/
private theorem quarterTurn_frame_formula
    (A : Plane →L[ℝ] E) (hA : Isometry A)
    (N : Submodule ℝ E) (hArange : A.toLinearMap.range = N)
    (J : E →L[ℝ] E) (hJrange : J.toLinearMap.range = N)
    (hskew : ∀ x y : E, ⟪x, J y⟫_ℝ = -⟪J x, y⟫_ℝ)
    (hnorm : ∀ w : E, w ∈ N → ‖J w‖ = ‖w‖) :
    let a : ℝ := ⟪A tangentVector, J (A normalVector)⟫_ℝ
    (a = 1 ∨ a = -1) ∧
      ∀ w : E, w ∈ N →
        J w = a • (⟪A normalVector, w⟫_ℝ • A tangentVector -
          ⟪A tangentVector, w⟫_ℝ • A normalVector) := by
  let a : ℝ := ⟪A tangentVector, J (A normalVector)⟫_ℝ
  change (a = 1 ∨ a = -1) ∧
    ∀ w : E, w ∈ N →
      J w = a • (⟪A normalVector, w⟫_ℝ • A tangentVector -
        ⟪A tangentVector, w⟫_ℝ • A normalVector)
  have hb := quarterTurn_frame_basis A hA N hArange J hJrange hskew hnorm
  change (a = 1 ∨ a = -1) ∧ a ∈ ({1, -1} : Set ℝ) ∧
    J (A normalVector) = a • A tangentVector ∧
    J (A tangentVector) = -a • A normalVector at hb
  rcases hb with ⟨ha, _, hJu, hJv⟩
  refine ⟨ha, ?_⟩
  intro w hw
  have hwA : w ∈ A.toLinearMap.range := by
    rw [hArange]
    exact hw
  have hc := frame_vector_coordinates A hA w hwA
  calc
    J w = J (⟪A normalVector, w⟫_ℝ • A normalVector +
        ⟪A tangentVector, w⟫_ℝ • A tangentVector) := congrArg J hc
    _ = ⟪A normalVector, w⟫_ℝ • J (A normalVector) +
        ⟪A tangentVector, w⟫_ℝ • J (A tangentVector) := by
      simp only [map_add, map_smul]
    _ = a • (⟪A normalVector, w⟫_ℝ • A tangentVector -
        ⟪A tangentVector, w⟫_ℝ • A normalVector) := by
      rw [hJu, hJv]
      simp only [smul_sub, smul_add, smul_neg, smul_smul, mul_neg, neg_smul,
        sub_eq_add_neg, mul_comm]

end FixedFibre

private theorem continuousOn_sign_locally_constant
    {X : Type u} [TopologicalSpace X]
    (a : X → ℝ) (U : Set X) (p : X)
    (hU : IsOpen U) (hp : p ∈ U) (ha : ContinuousOn a U)
    (hSign : ∀ x ∈ U, a x = 1 ∨ a x = -1) :
    ∃ V : Set X, IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧
      ∀ x ∈ V, a x = a p := by
  let V : Set X := U ∩ a ⁻¹' Set.Ioo (a p - 1) (a p + 1)
  refine ⟨V,?_,?_,?_,?_⟩
  · exact ha.isOpen_inter_preimage hU (isOpen_Ioo' _ _)
  · refine ⟨hp,?_,?_⟩ <;> linarith
  · exact Set.inter_subset_left
  · intro x hx
    change x ∈ U ∧ a p - 1 < a x ∧ a x < a p + 1 at hx
    rcases hx with ⟨hxU,hlo,hhi⟩
    rcases hSign p hp with hpSign | hpSign <;>
      rcases hSign x hxU with hxSign | hxSign
    · exact hxSign.trans hpSign.symm
    · linarith
    · linarith
    · exact hxSign.trans hpSign.symm

private theorem oriented_unit_pair_of_exact_rankOne_law
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (N : Submodule ℝ E) (hdim : Module.finrank ℝ N = 2)
    (o : Orientation ℝ N (Fin 2)) (J : E →L[ℝ] E)
    (hrange : J.range = N)
    (hskew : ∀ v w : E, inner ℝ (J v) w = -inner ℝ v (J w))
    (hnorm : ∀ v ∈ N, ‖J v‖ = ‖v‖)
    (hpositive : ∀ b : OrthonormalBasis (Fin 2) ℝ N,
      b.toBasis.orientation = o →
        J = InnerProductSpace.rankOne ℝ (b 1 : E) (b 0 : E) -
          InnerProductSpace.rankOne ℝ (b 0 : E) (b 1 : E))
    (s : N) (hs : ‖s‖ = 1) :
    ∃ B : OrthonormalBasis (Fin 2) ℝ N,
      B 0 = s ∧ (B 1 : E) = J (s : E) ∧ B.toBasis.orientation = o := by
  classical
  have htmem : J (s : E) ∈ N := by
    simpa only [hrange] using
      (show J (s : E) ∈ J.range from ⟨(s : E),rfl⟩)
  let t : N := ⟨J (s : E), htmem⟩
  have ht : ‖t‖ = 1 := by
    change ‖J (s : E)‖ = 1
    rw [hnorm (s : E) s.property]
    exact hs
  have hst : inner ℝ s t = 0 := by
    change inner ℝ (s : E) (J (s : E)) = 0
    have h := hskew (s : E) (s : E)
    rw [real_inner_comm] at h
    linarith
  have hon : Orthonormal ℝ ![s, t] := by
    constructor
    · intro i
      fin_cases i
      · simpa using hs
      · simpa using ht
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [real_inner_comm]
  have hcard : Fintype.card (Fin 2) = Module.finrank ℝ N := by
    simpa using hdim.symm
  let Bbase : Module.Basis (Fin 2) ℝ N :=
    basisOfOrthonormalOfCardEqFinrank hon hcard
  have honBbase : Orthonormal ℝ Bbase := by
    simpa [Bbase] using hon
  let B : OrthonormalBasis (Fin 2) ℝ N := Bbase.toOrthonormalBasis honBbase
  have hBv : (B : Fin 2 → N) = ![s, t] := by
    simp [B, Bbase]
  have hB0 : B 0 = s := by simpa using congrFun hBv 0
  have hB1 : B 1 = t := by simpa using congrFun hBv 1
  refine ⟨B, hB0, ?_, ?_⟩
  · rw [hB1]
  · by_contra hBo
    have ho : o = -B.toBasis.orientation :=
      (B.toBasis.orientation_ne_iff_eq_neg o).mp (Ne.symm hBo)
    let Cbase : Module.Basis (Fin 2) ℝ N :=
      B.toBasis.unitsSMul (Function.update 1 (1 : Fin 2) (-1))
    have honCbase : Orthonormal ℝ Cbase := by
      apply B.orthonormal.orthonormal_of_forall_eq_or_eq_neg
      intro i
      fin_cases i
      · left
        simp [Cbase, Module.Basis.unitsSMul_apply]
      · right
        simp [Cbase, Module.Basis.unitsSMul_apply]
    let C : OrthonormalBasis (Fin 2) ℝ N := Cbase.toOrthonormalBasis honCbase
    have hCo : C.toBasis.orientation = o := by
      calc
        C.toBasis.orientation = Cbase.orientation := by simp [C]
        _ = -B.toBasis.orientation := B.toBasis.orientation_neg_single 1
        _ = o := ho.symm
    have hC0 : (C 0 : E) = (s : E) := by
      simp [C, Cbase, Module.Basis.unitsSMul_apply, hB0]
    have hC1 : (C 1 : E) = -(t : E) := by
      simp [C, Cbase, Module.Basis.unitsSMul_apply, hB1]
    have hss : inner ℝ (s : E) (s : E) = 1 := by
      change inner ℝ s s = 1
      simp [real_inner_self_eq_norm_sq, hs]
    have htt : inner ℝ (t : E) (t : E) = 1 := by
      change inner ℝ t t = 1
      simp [real_inner_self_eq_norm_sq, ht]
    have hts : inner ℝ (t : E) (s : E) = 0 := by
      change inner ℝ t s = 0
      simpa [real_inner_comm] using hst
    have heval : J (s : E) = -(t : E) := by
      simpa only [ContinuousLinearMap.sub_apply, InnerProductSpace.rankOne_apply,
        hC0, hC1, inner_neg_left, hss, hts, neg_zero, zero_smul, one_smul, sub_zero] using
        congrArg (fun A : E →L[ℝ] E => A (s : E)) (hpositive C hCo)
    have hbad : (1 : ℝ) = -1 := by
      have h := congrArg (fun z : E => inner ℝ z (t : E)) heval
      change inner ℝ (t : E) (t : E) = inner ℝ (-(t : E)) (t : E) at h
      simpa only [inner_neg_left,htt] using h
    linarith

private theorem smooth_intrinsic_second_field
    (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    [IsManifold (𝓡 2) ∞ X] (i : X → SphereChart.E4)
    (hiSmooth : ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ i)
    (hiImm : ∀ p : X, Injective (mfderiv (𝓡 2) 𝓘(ℝ,SphereChart.E4) i p))
    (J : X → (SphereChart.E4 →L[ℝ] SphereChart.E4))
    (hJ : Continuous J)
    (hRange : ∀ p : X, (J p).range = normalPlane X i p)
    (hSkew : ∀ (p : X) (v w : SphereChart.E4),
      ⟪J p v,w⟫_ℝ = -⟪v,J p w⟫_ℝ)
    (hNorm : ∀ (p : X) (v : SphereChart.E4),
      v ∈ normalPlane X i p → ‖J p v‖ = ‖v‖)
    (sInfinity : X → SphereChart.E4)
    (hsInfinity : ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ sInfinity)
    (hNormalUnit : ∀ p : X,
      sInfinity p ∈ normalPlane X i p ∧ ‖sInfinity p‖ = 1) :
    let tInfinity : X → SphereChart.E4 := fun p => J p (sInfinity p)
    ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ tInfinity ∧
    ∀ p : X, tInfinity p ∈ normalPlane X i p ∧
      ‖tInfinity p‖ = 1 ∧ ⟪sInfinity p,tInfinity p⟫_ℝ = 0 := by
  dsimp only
  refine ⟨?_,?_⟩
  · intro p
    let d : OpenPartialHomeomorph X Plane := chartAt Plane p
    have hp : p ∈ d.source := mem_chart_source Plane p
    have hd : d ∈ IsManifold.maximalAtlas (𝓡 2) ∞ X :=
      IsManifold.chart_mem_maximalAtlas p
    obtain ⟨V,hV,hy0,hVtarget,A,hA,hFrame⟩ :=
      (actual_smooth_normal_projector_and_local_frames X i hiSmooth hiImm).2
        d hd (d p) (d.map_source hp)
    let u : Plane → SphereChart.E4 := fun y => A y normalVector
    let v : Plane → SphereChart.E4 := fun y => A y tangentVector
    let a : Plane → ℝ := fun y => ⟪v y,J (d.symm y) (u y)⟫_ℝ
    have hu : ContDiffOn ℝ ∞ u V :=
      hA.clm_apply (contDiffOn_const (c := normalVector))
    have hv : ContDiffOn ℝ ∞ v V :=
      hA.clm_apply (contDiffOn_const (c := tangentVector))
    have hJchart : ContinuousOn (fun y => J (d.symm y)) V :=
      hJ.comp_continuousOn (d.continuousOn_symm.mono hVtarget)
    have ha : ContinuousOn a V :=
      hv.continuousOn.inner (hJchart.clm_apply hu.continuousOn)
    have hSkew' (y : Plane) : ∀ x z : SphereChart.E4,
        ⟪x,J (d.symm y) z⟫_ℝ = -⟪J (d.symm y) x,z⟫_ℝ := by
      intro x z
      linarith [hSkew (d.symm y) x z]
    have hSign : ∀ y ∈ V, a y = 1 ∨ a y = -1 := by
      intro y hy
      have hf := quarterTurn_frame_formula (A y) (hFrame y hy).1
        (normalPlane X i (d.symm y)) (hFrame y hy).2
        (J (d.symm y)) (hRange (d.symm y)) (hSkew' y) (hNorm (d.symm y))
      simpa only [a,u,v] using hf.1
    obtain ⟨W,hW,hyW,hWV,hConst⟩ :=
      continuousOn_sign_locally_constant a V (d p) hV hy0 ha hSign
    have hsChart : ContDiffOn ℝ ∞ (fun y : Plane => sInfinity (d.symm y)) V := by
      intro y hy
      have hInv : ContMDiffAt (𝓡 2) (𝓡 2) ∞ d.symm y :=
        contMDiffAt_symm_of_mem_maximalAtlas hd (hVtarget hy)
      exact (hsInfinity.contMDiffAt.comp y hInv).contDiffAt.contDiffWithinAt
    have hFormula : ∀ y ∈ W,
        J (d.symm y) (sInfinity (d.symm y)) =
          a (d p) • (⟪u y,sInfinity (d.symm y)⟫_ℝ • v y -
            ⟪v y,sInfinity (d.symm y)⟫_ℝ • u y) := by
      intro y hy
      have hf := quarterTurn_frame_formula (A y) (hFrame y (hWV hy)).1
        (normalPlane X i (d.symm y)) (hFrame y (hWV hy)).2
        (J (d.symm y)) (hRange (d.symm y)) (hSkew' y) (hNorm (d.symm y))
      calc
        J (d.symm y) (sInfinity (d.symm y)) =
            a y • (⟪u y,sInfinity (d.symm y)⟫_ℝ • v y -
              ⟪v y,sInfinity (d.symm y)⟫_ℝ • u y) := by
          simpa only [a,u,v] using
            hf.2 (sInfinity (d.symm y)) (hNormalUnit (d.symm y)).1
        _ = a (d p) • (⟪u y,sInfinity (d.symm y)⟫_ℝ • v y -
              ⟪v y,sInfinity (d.symm y)⟫_ℝ • u y) := by rw [hConst y hy]
    have hSmoothFormula : ContDiffOn ℝ ∞
        (fun y => a (d p) • (⟪u y,sInfinity (d.symm y)⟫_ℝ • v y -
          ⟪v y,sInfinity (d.symm y)⟫_ℝ • u y)) W :=
      ContDiffOn.const_smul (a (d p))
        ((((hu.mono hWV).inner ℝ (hsChart.mono hWV)).smul (hv.mono hWV)).sub
          (((hv.mono hWV).inner ℝ (hsChart.mono hWV)).smul (hu.mono hWV)))
    have hJs : ContDiffOn ℝ ∞
        (fun y => J (d.symm y) (sInfinity (d.symm y))) W :=
      hSmoothFormula.congr hFormula
    have hFixed : ContDiffAt ℝ ∞
        (fun y => J (d.symm y) (sInfinity (d.symm y))) (d p) :=
      hJs.contDiffAt (hW.mem_nhds hyW)
    have hChart : ContMDiffAt (𝓡 2) (𝓡 2) ∞ d p :=
      contMDiffAt_of_mem_maximalAtlas hd hp
    have hComp : ContMDiffAt (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞
        (fun q : X => J (d.symm (d q)) (sInfinity (d.symm (d q)))) p :=
      hFixed.comp_contMDiffAt hChart
    exact hComp.congr_of_eventuallyEq
      ((d.eventually_left_inverse hp).mono fun q hq =>
        congrArg (fun z : X => J z (sInfinity z)) hq.symm)
  · intro p
    refine ⟨?_,?_,?_⟩
    · rw [← hRange p]
      exact ⟨sInfinity p,rfl⟩
    · exact (hNorm p (sInfinity p) (hNormalUnit p).1).trans (hNormalUnit p).2
    · have h := hSkew p (sInfinity p) (sInfinity p)
      have hc := real_inner_comm (sInfinity p) (J p (sInfinity p))
      linarith

/-- Pointwise positive ON bases are conclusions; no continuity of these basis DATA
is asserted. The actual two ambient fields are the named smooth functions. -/
private theorem smooth_intrinsic_second_field_oriented
    (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    [IsManifold (𝓡 2) ∞ X] (i : X → SphereChart.E4)
    (hiSmooth : ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ i)
    (hiImm : ∀ p : X, Injective (mfderiv (𝓡 2) 𝓘(ℝ,SphereChart.E4) i p))
    (oN : (p : X) → Orientation ℝ (normalPlane X i p) (Fin 2))
    (J : X → (SphereChart.E4 →L[ℝ] SphereChart.E4))
    (hJ : Continuous J)
    (hRange : ∀ p : X, (J p).range = normalPlane X i p)
    (hSkew : ∀ (p : X) (v w : SphereChart.E4),
      ⟪J p v,w⟫_ℝ = -⟪v,J p w⟫_ℝ)
    (hNorm : ∀ (p : X) (v : SphereChart.E4),
      v ∈ normalPlane X i p → ‖J p v‖ = ‖v‖)
    (hPositive : ∀ (p : X) (b : OrthonormalBasis (Fin 2) ℝ (normalPlane X i p)),
      b.toBasis.orientation = oN p →
        J p = InnerProductSpace.rankOne ℝ (b 1 : SphereChart.E4) (b 0 : SphereChart.E4) -
          InnerProductSpace.rankOne ℝ (b 0 : SphereChart.E4) (b 1 : SphereChart.E4))
    (sInfinity : X → SphereChart.E4)
    (hsInfinity : ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ sInfinity)
    (hNormalUnit : ∀ p : X,
      sInfinity p ∈ normalPlane X i p ∧ ‖sInfinity p‖ = 1) :
    let tInfinity : X → SphereChart.E4 := fun p => J p (sInfinity p)
    ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ tInfinity ∧
    (∀ p : X, tInfinity p ∈ normalPlane X i p ∧
      ‖tInfinity p‖ = 1 ∧ ⟪sInfinity p,tInfinity p⟫_ℝ = 0) ∧
    ∀ p : X, ∃ B : OrthonormalBasis (Fin 2) ℝ (normalPlane X i p),
      (B 0 : SphereChart.E4) = sInfinity p ∧
      (B 1 : SphereChart.E4) = tInfinity p ∧ B.toBasis.orientation = oN p := by
  dsimp only
  have hSecond := smooth_intrinsic_second_field X i hiSmooth hiImm
    J hJ hRange hSkew hNorm sInfinity hsInfinity hNormalUnit
  refine ⟨hSecond.1,hSecond.2,?_⟩
  intro p
  obtain ⟨B,hB0,hB1,hBo⟩ := oriented_unit_pair_of_exact_rankOne_law
    (normalPlane X i p) (normalPlane_finrank X i p (hiImm p)) (oN p) (J p)
    (hRange p) (hSkew p) (hNorm p) (hPositive p)
    (⟨sInfinity p,(hNormalUnit p).1⟩ : normalPlane X i p) (hNormalUnit p).2
  refine ⟨B,?_,hB1,hBo⟩
  exact congrArg (fun z : normalPlane X i p => (z : SphereChart.E4)) hB0

/-- All original packet conclusions, with the SAME smooth positive normal pair. -/
theorem ball_safe_packet_actual_smooth_normal_frame :
∀ (e : (Plane × Plane) ≃L[ℝ] SphereChart.E4)
          (c : Plane ≃L[ℝ] ℂ)
          (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
          (w : ClassicalSliceWitness.{u} (targetKnot m))
          (P : BallSafeChosenPacket m hm h2 w),
          ∃ cSigma : ChartedSpace Plane P.Sigma,
            letI : ChartedSpace Plane P.Sigma := cSigma
            ∃ hM : IsManifold (𝓡 2) ∞ P.Sigma,
              letI : IsManifold (𝓡 2) ∞ P.Sigma := hM
              ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ P.iSigma ∧
              (∀ p : P.Sigma, Injective
                (mfderiv (𝓡 2) 𝓘(ℝ,SphereChart.E4) P.iSigma p)) ∧
              ∃ C : Set (OpenPartialHomeomorph P.Sigma Plane),
                (∀ p : P.Sigma, ∃ d ∈ C, p ∈ d.source) ∧
                C ⊆ IsManifold.maximalAtlas (𝓡 2) ∞ P.Sigma ∧
                (∀ d1 ∈ C, ∀ d2 ∈ C,
                  ∀ y ∈ (d1.symm.trans d2).source,
                    0 < LinearMap.det (fderiv ℝ (d1.symm.trans d2) y).toLinearMap) ∧
                ∃ A : ∀ p : P.Sigma, LocalNormalChartData e P.iSigma C p,
                  ∃ hZero : ∀ p : P.Sigma, ∀ y ∈ (A p).E.source,
                      y ∈ P.K ↔ ((A p).E y).2 = 0,
                    (∀ p q : P.Sigma,
                      overlapRelativeFunctional.{u} c (A p).E (A q).E (A q).E P.K
                        (hZero q) (fun _ hx => hx.2) =
                      overlapRelativeFunctional.{u} c (A p).E (A q).E (A p).E P.K
                        (hZero p) (fun _ hx => hx.1)) ∧
                    ∃ mu : H1Z (ULift.{u} {x : SphereChart.E4 // x ∉ P.K}) →ₗ[ℤ] ℤ,
                      ∃ F : C(ULift.{u} {x : SphereChart.E4 // x ∉ P.K}, AddCircle (1 : ℝ)),
(
(
(((∀ (x : ULift.{u} {x : SphereChart.E4 // x ∉ P.K})
                                              (gamma : Path x x) (Gamma : C(I, ℝ)),
                                              (∀ s, (Gamma s : AddCircle (1 : ℝ)) = F (gamma s)) →
                                              Gamma 1 - Gamma 0 = (mu (loopClassZ gamma) : ℝ)) ∧
                                            ∀ (p : P.Sigma) (a : Plane) (D : ProductBallData c (A p).E a),
                                              mu (((H1ZFunctor.{u}).map (TopCat.ofHom
                                                  (globalPuncturedPatchInclusion.{u} c (A p).E P.K a D))).hom
                                                (loopClassZ (liftedPatchPositiveLoop.{u} c (A p).E P.K (hZero p) a D))) = 1 ∧
                                              let gamma := (liftedPatchPositiveLoop.{u} c (A p).E P.K (hZero p) a D).map
                                                (globalPuncturedPatchInclusion.{u} c (A p).E P.K a D).continuous
                                              ∀ (r : ℝ) (hr : F (gamma 0) = (r : AddCircle (1 : ℝ))),
                                                let Gamma := (AddCircle.isCoveringMap_coe (1 : ℝ)).liftPath
                                                  (F.comp gamma.toContinuousMap) r hr
                                                Gamma 0 = r ∧
                                                  (∀ s, (Gamma s : AddCircle (1 : ℝ)) = F (gamma s)) ∧
                                                  Gamma 1 - r = 1) ∧
                        ∀ (p : P.Sigma) (a : Plane) (D : ProductBallData c (A p).E a),
                          let theta : C(ULift.{u} (PuncturedPatch c (A p).E P.K a D), AddCircle (1 : ℝ)) :=
                            (AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)).symm.toContinuousMap.comp
                              ((⟨ULift.down, continuous_uliftDown⟩ : C(ULift.{u} Circle, Circle)).comp
                                (liftedPuncturedPatchCircleHomotopyEquiv c (A p).E P.K (hZero p) a D).toFun)
                          ∃ h : C(ULift.{u} (PuncturedPatch c (A p).E P.K a D), ℝ),
                            ∀ y : ULift.{u} (PuncturedPatch c (A p).E P.K a D),
                              (h y : AddCircle (1 : ℝ)) =
                                F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) y) - theta y) ∧
(∀ p : P.Sigma, Module.finrank ℝ (normalPlane P.Sigma P.iSigma p) = 2) ∧
(∀ p : P.Sigma, (normalProjector P.Sigma P.iSigma p).range =
  normalPlane P.Sigma P.iSigma p) ∧
Continuous (fun p : P.Sigma => normalProjector P.Sigma P.iSigma p) ∧
∀ (p : P.Sigma) (a : Plane) (D : ProductBallData c (A p).E a),
  let T : Type := ↥(Metric.ball a D.ρ)
  let R : Type := BoundedRadius D.η
  let r0 : R := ⟨D.η / 2, by constructor <;> linarith [D.normal_positive]⟩
  let theta : C(ULift.{u} (PuncturedPatch c (A p).E P.K a D), AddCircle (1 : ℝ)) :=
    (AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)).symm.toContinuousMap.comp
      ((⟨ULift.down, continuous_uliftDown⟩ : C(ULift.{u} Circle, Circle)).comp
        (liftedPuncturedPatchCircleHomotopyEquiv c (A p).E P.K (hZero p) a D).toFun)
  ∃ J : ((T × R) × AddCircle (1 : ℝ)) ≃ₜ
      ULift.{u} (PuncturedPatch c (A p).E P.K a D),
    (∀ (b : T × R) (z : AddCircle (1 : ℝ)),
      J (b,z) = ULift.up
        ((puncturedPatchHomeomorph c (A p).E P.K (hZero p) a D).symm
          (b.1,(puncturedDiskPolar D.η).symm
            ((AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)) z,b.2)))) ∧
    (∀ (b : T × R) (z : AddCircle (1 : ℝ)), theta (J (b,z)) = z) ∧
    ∃ h : C(ULift.{u} (PuncturedPatch c (A p).E P.K a D), ℝ),
      (∀ y : ULift.{u} (PuncturedPatch c (A p).E P.K a D),
        (h y : AddCircle (1 : ℝ)) =
          F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) y) - theta y) ∧
      ∃ k : C(T, ℝ),
        (∀ v : T, k v = h (J ((v,r0),0))) ∧
      (∀ v : T, (k v : AddCircle (1 : ℝ)) =
        F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) (J ((v,r0),0)))) ∧
      (∀ (v : T) (r : R) (z : AddCircle (1 : ℝ)),
        F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) (J ((v,r),z))) -
          (F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) (J ((v,r0),0))) + z) =
            ((h (J ((v,r),z)) - k v : ℝ) : AddCircle (1 : ℝ))) ∧
      ∃ H : C(I × ((T × R) × AddCircle (1 : ℝ)), AddCircle (1 : ℝ)),
        (∀ (t : I) (v : T) (r : R) (z : AddCircle (1 : ℝ)),
          H (t,((v,r),z)) =
            F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) (J ((v,r),z))) -
              (((t : ℝ) * (h (J ((v,r),z)) - k v) : ℝ) : AddCircle (1 : ℝ))) ∧
        (∀ (b : T × R) (z : AddCircle (1 : ℝ)), H (0,(b,z)) =
          F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) (J (b,z)))) ∧
        (∀ (v : T) (r : R) (z : AddCircle (1 : ℝ)), H (1,((v,r),z)) =
          F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) (J ((v,r0),0))) + z) ∧
        (∀ (v : T) (r : R) (z : AddCircle (1 : ℝ)),
          H (1,((v,r),z)) - z = (k v : AddCircle (1 : ℝ))) ∧
        (∀ (t : I) (v : T), H (t,((v,r0),0)) =
          F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) (J ((v,r0),0)))) ∧
        (∀ (v : T) (r : R) (z w : AddCircle (1 : ℝ)),
          H (1,((v,r),z+w)) = H (1,((v,r),z)) + w) ∧
        (∀ (v : T) (r1 r2 : R) (z : AddCircle (1 : ℝ)),
          H (1,((v,r1),z)) = H (1,((v,r2),z)))
) ∧
let columns : SphereChart.E4 → SphereChart.E4 → Plane →L[ℝ] SphereChart.E4 :=
  fun a b =>
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).smulRight a +
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).smulRight b
let detTN : OpenPartialHomeomorph P.Sigma Plane → P.Sigma →
    SphereChart.E4 → SphereChart.E4 → ℝ := fun d p a b =>
  LinearMap.det
    (e.symm.toContinuousLinearMap.comp
      ((fderiv ℝ (fun z : Plane => P.iSigma (d.symm z)) (d p)).comp
        (ContinuousLinearMap.fst ℝ Plane Plane) +
        (columns a b).comp (ContinuousLinearMap.snd ℝ Plane Plane))).toLinearMap
∃ (oN : (p : P.Sigma) → Orientation ℝ (normalPlane P.Sigma P.iSigma p) (Fin 2))
    (quarterTurn : P.Sigma → (SphereChart.E4 →L[ℝ] SphereChart.E4))
    (R : C(Circle × normalTotalSpace P.Sigma P.iSigma, normalTotalSpace P.Sigma P.iSigma))
    (Ru : C(Circle × unitNormalTotalSpace P.Sigma P.iSigma, unitNormalTotalSpace P.Sigma P.iSigma)),
(Continuous quarterTurn ∧
  (∀ (p : P.Sigma) (d : OpenPartialHomeomorph P.Sigma Plane), d ∈ C → p ∈ d.source →
    ∀ b : Basis (Fin 2) ℝ (normalPlane P.Sigma P.iSigma p),
      b.orientation = oN p ↔ 0 < detTN d p (b 0 : SphereChart.E4) (b 1 : SphereChart.E4)) ∧
  (∀ (p : P.Sigma) (b : OrthonormalBasis (Fin 2) ℝ (normalPlane P.Sigma P.iSigma p)),
    b.toBasis.orientation = oN p →
      quarterTurn p = InnerProductSpace.rankOne ℝ (b 1 : SphereChart.E4) (b 0 : SphereChart.E4) -
        InnerProductSpace.rankOne ℝ (b 0 : SphereChart.E4) (b 1 : SphereChart.E4)) ∧
  (∀ p : P.Sigma, (quarterTurn p).comp (quarterTurn p) = -(normalProjector P.Sigma P.iSigma p) ∧
    (quarterTurn p).range = normalPlane P.Sigma P.iSigma p ∧
    (∀ v ∈ tangentPlane P.Sigma P.iSigma p, quarterTurn p v = 0) ∧
    (∀ v w : SphereChart.E4, ⟪quarterTurn p v,w⟫_ℝ = -⟪v,quarterTurn p w⟫_ℝ) ∧
    (∀ v ∈ normalPlane P.Sigma P.iSigma p, ‖quarterTurn p v‖ = ‖v‖)) ∧
  (∀ (z : Circle) (v : normalTotalSpace P.Sigma P.iSigma),
    normalProjection P.Sigma P.iSigma (R (z,v)) = normalProjection P.Sigma P.iSigma v ∧
    (R (z,v)).val.2 = (z : ℂ).re • v.val.2 + (z : ℂ).im • quarterTurn v.val.1 v.val.2 ∧
    ‖(R (z,v)).val.2‖ = ‖v.val.2‖) ∧
  (∀ v : normalTotalSpace P.Sigma P.iSigma, R (1,v) = v) ∧
  (∀ (z w : Circle) (v : normalTotalSpace P.Sigma P.iSigma), R (z*w,v) = R (z,R (w,v))) ∧
  (∀ z : Circle, Bijective (fun v : normalTotalSpace P.Sigma P.iSigma => R (z,v))) ∧
  (∀ (z : Circle) (v : unitNormalTotalSpace P.Sigma P.iSigma),
    unitNormalProjection P.Sigma P.iSigma (Ru (z,v)) = unitNormalProjection P.Sigma P.iSigma v ∧
    (Ru (z,v)).val.2 = (z : ℂ).re • v.val.2 + (z : ℂ).im • quarterTurn v.val.1 v.val.2 ∧
    R (z,⟨v.val,v.property.1⟩) = ⟨(Ru (z,v)).val,(Ru (z,v)).property.1⟩) ∧
  (∀ v : unitNormalTotalSpace P.Sigma P.iSigma, Ru (1,v) = v) ∧
  (∀ (z w : Circle) (v : unitNormalTotalSpace P.Sigma P.iSigma), Ru (z*w,v) = Ru (z,Ru (w,v))) ∧
  (∀ z : Circle, Bijective (fun v : unitNormalTotalSpace P.Sigma P.iSigma => Ru (z,v))) ∧
  (∀ (v w : unitNormalTotalSpace P.Sigma P.iSigma),
    unitNormalProjection P.Sigma P.iSigma v = unitNormalProjection P.Sigma P.iSigma w →
      ∃! z : Circle, Ru (z,v) = w) ∧
  (∀ (z : Circle) (v : unitNormalTotalSpace P.Sigma P.iSigma), Ru (z,v) = v ↔ z = 1)) ∧
let cMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  LinearMap.toMatrix ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis)
    Complex.basisOneI c.toLinearEquiv.toLinearMap
let δc : ℝ := cMatrix.det
let «σ» : ℤ := if 0 < δc then 1 else -1
δc ≠ 0 ∧ («σ» = 1 ∨ «σ» = -1) ∧
∃ (muG : H1Z (ULift.{u} {x : SphereChart.E4 // x ∉ P.K}) →ₗ[ℤ] ℤ)
  (G : C(ULift.{u} {x : SphereChart.E4 // x ∉ P.K}, AddCircle (1 : ℝ))),
  (∀ y, G y = «σ» • F y) ∧
  (∀ z, muG z = «σ» * mu z) ∧
  LinearMap.ker muG = LinearMap.ker mu ∧
  (∀ (x : ULift.{u} {x : SphereChart.E4 // x ∉ P.K})
      (gamma : Path x x) (Gamma : C(I, ℝ)),
    (∀ s, (Gamma s : AddCircle (1 : ℝ)) = G (gamma s)) →
      Gamma 1 - Gamma 0 = (muG (loopClassZ gamma) : ℝ)) ∧
  (
  ∀ (p : P.Sigma) (D : ProductBallData c (A p).E (0 : Plane)),
    ∃ ε0 : ℝ, 0 < ε0 ∧
      ∀ (b : OrthonormalBasis (Fin 2) ℝ (normalPlane P.Sigma P.iSigma p)),
        b.toBasis.orientation = oN p →
        ∀ ε : ℝ, 0 < ε → ε < ε0 →
          ∃ nu : C(Circle, PuncturedPatch c (A p).E P.K (0 : Plane) D),
            (∀ z : Circle, (nu z).val = P.iSigma p + ε •
              ((z : ℂ).re • (b 0 : SphereChart.E4) +
                (z : ℂ).im • (b 1 : SphereChart.E4))) ∧
            quarterTurn p (b 0 : SphereChart.E4) = (b 1 : SphereChart.E4) ∧
            ∃ v0 : unitNormalTotalSpace P.Sigma P.iSigma,
              v0.val.1 = p ∧ v0.val.2 = (b 0 : SphereChart.E4) ∧
              (∀ z : Circle,
                (nu z).val = P.iSigma p + ε • (Ru (z,v0)).val.2 ∧
                (nu z).val = P.iSigma p + ε •
                  (R (z,⟨v0.val,v0.property.1⟩)).val.2) ∧
            let localGamma := (positiveLoop.map nu.continuous).map
              (continuous_uliftUp (X := PuncturedPatch c (A p).E P.K (0 : Plane) D))
            let gamma := localGamma.map
              (globalPuncturedPatchInclusion.{u} c (A p).E P.K (0 : Plane) D).continuous
            loopClassZ localGamma = «σ» • loopClassZ
              (liftedPatchPositiveLoop.{u} c (A p).E P.K (hZero p) (0 : Plane) D) ∧
            mu (loopClassZ gamma) = «σ» ∧ muG (loopClassZ gamma) = 1 ∧
            (∀ Gamma : C(I, ℝ),
              (∀ s, (Gamma s : AddCircle (1 : ℝ)) = F (gamma s)) →
                Gamma 1 - Gamma 0 = («σ» : ℝ)) ∧
            (∀ Gamma : C(I, ℝ),
              (∀ s, (Gamma s : AddCircle (1 : ℝ)) = G (gamma s)) →
                Gamma 1 - Gamma 0 = 1)
  ) ∧
let N := normalTotalSpace P.Sigma P.iSigma
let T : N → SphereChart.E4 := fun z => P.iSigma z.val.1 + z.val.2
∃ (epsilonTube : ℝ) (hEpsilonTube : 0 < epsilonTube),
  let D : Set N := {z | ‖z.val.2‖ < epsilonTube}
  ∃ hU : IsOpen (T '' D),
    let U : TopologicalSpace.Opens SphereChart.E4 := ⟨T '' D,hU⟩
    ∃ H : D ≃ₜ U,
      (∀ z : D, (H z).val = T z.val) ∧
      let piTube : U → P.Sigma := fun y => (H.symm y).val.val.1
      let nuTube : U → SphereChart.E4 := fun y => (H.symm y).val.val.2
      ContMDiff 𝓘(ℝ,SphereChart.E4) (𝓡 2) ∞ piTube ∧
      ContMDiff 𝓘(ℝ,SphereChart.E4) 𝓘(ℝ,SphereChart.E4) ∞ nuTube ∧
      (∀ y : U, nuTube y ∈ normalPlane P.Sigma P.iSigma (piTube y) ∧
        ‖nuTube y‖ < epsilonTube ∧ P.iSigma (piTube y) + nuTube y = y.val) ∧
      (∀ p : P.Sigma, ∃ hp : ‖(0 : SphereChart.E4)‖ < epsilonTube,
        let zp : D := ⟨⟨(p,0),(normalPlane P.Sigma P.iSigma p).zero_mem⟩,hp⟩
        (H zp).val = P.iSigma p ∧ piTube (H zp) = p ∧ nuTube (H zp) = 0) ∧
      (∀ z : D, z.val.val.2 ≠ 0 → (H z).val ∉ Set.range P.iSigma) ∧
      (∀ z : D, z.val.val.2 ≠ 0 → (H z).val ∉ P.K) ∧
      let Y := unitNormalTotalSpace P.Sigma P.iSigma
      let circleTime : ℝ → Circle := fun t =>
        AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
          (t : AddCircle (1 : ℝ))
      let rho : ℝ → Y → Y := fun t v => Ru (circleTime t,v)
      Continuous (fun tv : ℝ × Y => rho tv.1 tv.2) ∧
      (∀ v : Y, rho 0 v = v) ∧
      (∀ s t : ℝ, ∀ v : Y, rho (s+t) v = rho s (rho t v)) ∧
      (∀ v : Y, rho 1 v = v) ∧
      ∀ (r : ℝ), 0 < r → r < epsilonTube →
        ∃ E : C(Y, ULift.{u} {x : SphereChart.E4 // x ∉ P.K}),
          (∀ v : Y, (E v).down.val = P.iSigma v.val.1 + r • v.val.2) ∧
          (∀ v : Y, ∀ ell : C(I, ℝ),
            (∀ s : I, (ell s : AddCircle (1 : ℝ)) =
              G (E (rho (s : ℝ) v))) →
            ell 1 - ell 0 = 1) ∧
          let f : C(Y, AddCircle (1 : ℝ)) := G.comp E
          ∃ Q : C(Y, ℝ), ∃ g : C(Y, AddCircle (1 : ℝ)),
            (∀ v : Y, g v = f v + (Q v : AddCircle (1 : ℝ))) ∧
            (∀ t : ℝ, ∀ v : Y, g (rho t v) = (t : AddCircle (1 : ℝ)) + g v) ∧
             ∃ s0 : C(P.Sigma,SphereChart.E4),
               (∀ p : P.Sigma, s0 p ∈ normalPlane P.Sigma P.iSigma p ∧ ‖s0 p‖ = 1) ∧
               (∀ v : Y, g v = 0 ↔ v.val.2 = s0 v.val.1) ∧
               ∃ sInfinity : P.Sigma → SphereChart.E4,
                 ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ sInfinity ∧
                 (∀ p : P.Sigma, sInfinity p ∈ normalPlane P.Sigma P.iSigma p ∧
                   ‖sInfinity p‖ = 1) ∧
                 (∀ p : P.Sigma, ‖sInfinity p - s0 p‖ < (1 / 2 : ℝ)) ∧
                  let tInfinity : P.Sigma → SphereChart.E4 :=
                    fun p => quarterTurn p (sInfinity p)
                  ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ tInfinity ∧
                  (∀ p : P.Sigma, tInfinity p ∈ normalPlane P.Sigma P.iSigma p ∧
                    ‖tInfinity p‖ = 1 ∧ ⟪sInfinity p,tInfinity p⟫_ℝ = 0) ∧
                  ∀ p : P.Sigma,
                    ∃ B : OrthonormalBasis (Fin 2) ℝ (normalPlane P.Sigma P.iSigma p),
                      (B 0 : SphereChart.E4) = sInfinity p ∧
                      (B 1 : SphereChart.E4) = tInfinity p ∧
                        B.toBasis.orientation = oN p
) := by
  intro e c m hm h2 w P
  obtain ⟨cSigma,hM,hiSmooth,hiImm,C,hCover,hMax,hPositive,A,hZero,hAgree,mu,F,
      hEarlier,oN,quarterTurn,R,Ru,hActions,hDelta,hSign,muG,G,hG,hMuG,hKer,hGAll,hLocal,
      epsilonTube,hEpsilonTube,hU,H,hForward,hPi,hNu,hCoordinates,hZeroSection,
      hOffRange,hOffK,hTimeContinuous,hTimeZero,hTimeAdd,hTimeOne,hRadius⟩ :=
    Task0304ActualPacketSmoothNormalSection.ball_safe_packet_actual_smooth_normal_section
      e c m hm h2 w P
  letI : ChartedSpace Plane P.Sigma := cSigma
  letI : IsManifold (𝓡 2) ∞ P.Sigma := hM
  have hQuarter := hActions.1
  have hBasis := hActions.2.2.1
  have hQuarterLaws := hActions.2.2.2.1
  refine ⟨cSigma,hM,hiSmooth,hiImm,C,hCover,hMax,hPositive,A,hZero,hAgree,mu,F,
    hEarlier,oN,quarterTurn,R,Ru,hActions,hDelta,hSign,muG,G,hG,hMuG,hKer,hGAll,hLocal,
    epsilonTube,hEpsilonTube,hU,H,hForward,hPi,hNu,hCoordinates,hZeroSection,
    hOffRange,hOffK,hTimeContinuous,hTimeZero,hTimeAdd,hTimeOne,?_⟩
  intro r hr hrTube
  obtain ⟨E,hE,hDegree,Q,g,hCorrection,hEquiv,s0,hs0,hGZero,
      sInfinity,hsInfinity,hNormalInfinity,hApproxInfinity⟩ := hRadius r hr hrTube
  have hSecond := smooth_intrinsic_second_field_oriented
    P.Sigma P.iSigma hiSmooth hiImm oN quarterTurn hQuarter
    (fun p => (hQuarterLaws p).2.1)
    (fun p => (hQuarterLaws p).2.2.2.1)
    (fun p => (hQuarterLaws p).2.2.2.2)
    hBasis sInfinity hsInfinity hNormalInfinity
  exact ⟨E,hE,hDegree,Q,g,hCorrection,hEquiv,s0,hs0,hGZero,
    sInfinity,hsInfinity,hNormalInfinity,hApproxInfinity,
    hSecond.1,hSecond.2.1,hSecond.2.2⟩

end KnotHolonomy.ProofExecution20261021.Task0304ActualPacketSmoothNormalFrame
