import KnotHolonomy.ProofExecution20261021.Task0304ActualGlobalMeridianMonodromy
import KnotHolonomy.ProofExecution20261021.Task0304ActualCircleCharacterRealization
import Mathlib.Tactic

/-!
SOURCE_ONLY_NOT_LEAN_CHECKED.

This consumer retains every original witness and every SAME supplied packet.
The accepted original-packet path avoidance proves path connectivity of the
literal physical complement. The actual M291 map is constructed once from the
SAME M168 integral functional. Its period formula is then proved at EVERY
basepoint, not merely at the chosen anchor. In particular the SAME single map
has period +1 on ALL literal included physical positive patch loops.

The two basepoint bridges below are actual constructions. Integer singular
opcycles cancel a path and its reverse, while a real lift of the reverse
connecting path, the supplied lifted loop, and a deck translate of the reverse
connecting lift form an actual lift of the conjugated loop.

M291 and this consumer are future SOURCE ONLY dependencies. No registration,
native check, canonical adoption, smooth or exact polar germ, coherent framing,
W, Gauss map, or whole-03.04 completion is claimed.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u
open Set Function CategoryTheory AlgebraicTopology unitInterval
open scoped Manifold ContDiff Topology InnerProductSpace
open KnotHolonomy.Unknotting

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualPacketCircleMeridianMap

open KnotHolonomy.Geometry SurfaceLocalGeometry
open KnotHolonomy.Handoff20261011.ClassicalGenusComparison
open KnotHolonomy.Handoff20261011.TargetConvention
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open Task0304BallSafeDependentPacket Task0304BallSafeNormalTransitions
open Task0304ActualGeometricPathAvoidance
open Task0304ActualLocalMeridianFunctional Task0304ActualProductBallMeridianIso
open Task0304ActualWholeOverlapRelativeAgreement Task0304ActualGlobalMeridianFunctional
open Task0304ActualGlobalMeridianMonodromy
open Task0304ActualConvexMeridianCocycle Task0304ActualCechPartitionCircle
open Task0304ActualCircleCharacterRealization

-- These private helpers are the minimal actual integer-chain argument from
-- Independent20261013.IntegralPathOpcycles. That older module is not imported:
-- only the canonical IntegralSingularLoopClass boundary identities are used.
private def pathOpclass {X : Type u} [TopologicalSpace X] {a b : X}
    (p : Path a b) : integerCoefficient.{u} ⟶ (chainComplexZ X).opcycles 1 :=
  pathChainZ p ≫ (chainComplexZ X).pOpcycles 1

private theorem pathOpclass_refl {X : Type u} [TopologicalSpace X] (x : X) :
    pathOpclass (Path.refl x) = 0 := by
  unfold pathOpclass
  rw [pathChainZ, pathSimplex_refl, ← constantSimplex_boundaryZ x]
  simp only [Category.assoc, HomologicalComplex.d_pOpcycles, Limits.comp_zero]

private theorem pathOpclass_trans {X : Type u} [TopologicalSpace X] {a b c : X}
    (p : Path a b) (q : Path b c) :
    pathOpclass (p.trans q) = pathOpclass p + pathOpclass q := by
  have hz : (pathChainZ q - pathChainZ (p.trans q) + pathChainZ p) ≫
      (chainComplexZ X).pOpcycles 1 = 0 := by
    rw [← concatenationSimplex_boundaryZ p q, Category.assoc,
      HomologicalComplex.d_pOpcycles, Limits.comp_zero]
  simp only [Preadditive.add_comp, Preadditive.sub_comp] at hz
  change pathOpclass q - pathOpclass (p.trans q) + pathOpclass p = 0 at hz
  apply Eq.symm
  apply sub_eq_zero.mp
  calc
    pathOpclass p + pathOpclass q - pathOpclass (p.trans q) =
        pathOpclass q - pathOpclass (p.trans q) + pathOpclass p := by abel
    _ = 0 := hz

private theorem pathOpclass_homotopy {X : Type u} [TopologicalSpace X]
    {x : X} {p q : Path x x} (H : Path.Homotopy p q) :
    pathOpclass p = pathOpclass q := by
  have hz : (pathChainZ q - pathChainZ p) ≫ (chainComplexZ X).pOpcycles 1 = 0 := by
    rw [← homotopyPrismZ_boundary H, Category.assoc,
      HomologicalComplex.d_pOpcycles, Limits.comp_zero]
  simp only [Preadditive.sub_comp] at hz
  change pathOpclass q - pathOpclass p = 0 at hz
  exact (sub_eq_zero.mp hz).symm

private theorem pathOpclass_symm {X : Type u} [TopologicalSpace X] {a b : X}
    (p : Path a b) : pathOpclass p.symm = -pathOpclass p := by
  have hz : pathOpclass p + pathOpclass p.symm = 0 := by
    rw [← pathOpclass_trans]
    exact (pathOpclass_homotopy (Path.Homotopy.reflTransSymm p)).symm.trans
      (pathOpclass_refl a)
  apply add_left_cancel (a := pathOpclass p)
  simpa using hz

private theorem loopClassMap_homologyι {X : Type u} [TopologicalSpace X]
    {x : X} (gamma : Path x x) :
    loopClassMapZ gamma ≫ (chainComplexZ X).homologyι 1 = pathOpclass gamma := by
  rw [loopClassMapZ, Category.assoc, HomologicalComplex.homology_π_ι,
    ← Category.assoc, loopCycleZ_iCycles]
  rfl

/-- Actual integral singular H1 is unchanged by an actual change of basepoint.
The identity is proved before evaluating a functional and requires no Hurewicz
inverse, connectedness, or supplied conjugacy provider. -/
theorem actual_loopClassZ_basepoint_transport {X : Type u} [TopologicalSpace X]
    {x y : X} (eta : Path x y) (gamma : Path y y) :
    loopClassZ (eta.trans (gamma.trans eta.symm)) = loopClassZ gamma := by
  have h : loopClassMapZ (eta.trans (gamma.trans eta.symm)) = loopClassMapZ gamma := by
    apply (cancel_mono ((chainComplexZ X).homologyι 1)).1
    rw [loopClassMap_homologyι, loopClassMap_homologyι,
      pathOpclass_trans, pathOpclass_trans, pathOpclass_symm]
    abel
  exact congrArg (fun f : integerCoefficient.{u} ⟶ H1ZObject X =>
    f.hom (ULift.up (1 : ℤ))) h

private theorem trans_projects {X : Type u} [TopologicalSpace X]
    (F : C(X, AddCircle (1 : ℝ))) {x y z : X} {a b c : ℝ}
    (p : Path x y) (q : Path y z) (P : Path a b) (Q : Path b c)
    (hP : ∀ s, (P s : AddCircle (1 : ℝ)) = F (p s))
    (hQ : ∀ s, (Q s : AddCircle (1 : ℝ)) = F (q s)) :
    ∀ s, ((P.trans Q) s : AddCircle (1 : ℝ)) = F ((p.trans q) s) := by
  intro s
  simp only [Path.trans_apply]
  split_ifs
  · exact hP _
  · exact hQ _

/-- A literal real lift of a loop gives a literal real lift of its conjugate,
with exactly the same endpoint displacement. The construction works for every
initial real lift, and uses the actual additive-circle covering. -/
private theorem conjugate_real_lift {X : Type u} [TopologicalSpace X]
    (F : C(X, AddCircle (1 : ℝ))) {x0 x : X} (eta : Path x0 x)
    (gamma : Path x x) (Gamma : C(I, ℝ))
    (hGamma : ∀ s, (Gamma s : AddCircle (1 : ℝ)) = F (gamma s)) :
    ∃ L : C(I, ℝ),
      (∀ s, (L s : AddCircle (1 : ℝ)) = F ((eta.trans (gamma.trans eta.symm)) s)) ∧
      L 1 - L 0 = Gamma 1 - Gamma 0 := by
  let cov := AddCircle.isCoveringMap_coe (1 : ℝ)
  have hstart : (F.comp eta.symm.toContinuousMap) 0 =
      (Gamma 0 : AddCircle (1 : ℝ)) := by
    change F (eta.symm 0) = (Gamma 0 : AddCircle (1 : ℝ))
    simpa only [Path.source] using (hGamma 0).symm
  let B0 : C(I, ℝ) := cov.liftPath (F.comp eta.symm.toContinuousMap) (Gamma 0) hstart
  let B : Path (Gamma 0) (B0 1) :=
    ⟨B0, cov.liftPath_zero _ _ _, rfl⟩
  let G : Path (Gamma 0) (Gamma 1) := ⟨Gamma, rfl, rfl⟩
  let d : ℝ := Gamma 1 - Gamma 0
  let T : Path (Gamma 1) (B0 1 + d) :=
    { toFun := fun s => B s + d
      continuous_toFun := B.continuous.add continuous_const
      source' := by rw [B.source]; dsimp only [d]; ring
      target' := by rw [B.target] }
  have hB (s : I) : (B s : AddCircle (1 : ℝ)) = F (eta.symm s) :=
    congr_fun (cov.liftPath_lifts (F.comp eta.symm.toContinuousMap) (Gamma 0) hstart) s
  have hd : (d : AddCircle (1 : ℝ)) = 0 := by
    dsimp only [d]
    rw [AddCircle.coe_sub, hGamma 1, hGamma 0, gamma.target, gamma.source, sub_self]
  have hT (s : I) : (T s : AddCircle (1 : ℝ)) = F (eta.symm s) := by
    change ((B s + d : ℝ) : AddCircle (1 : ℝ)) = _
    rw [AddCircle.coe_add, hB, hd, add_zero]
  have hBrev (s : I) : (B.symm s : AddCircle (1 : ℝ)) = F (eta s) := by
    simpa only [Path.symm_apply, Function.comp_apply, unitInterval.symm_symm] using
      hB (unitInterval.symm s)
  let L : Path (B0 1) (B0 1 + d) := B.symm.trans (G.trans T)
  refine ⟨L.toContinuousMap,
    trans_projects F eta (gamma.trans eta.symm) B.symm (G.trans T) hBrev
      (trans_projects F gamma eta.symm G T hGamma hT), ?_⟩
  change L 1 - L 0 = d
  rw [L.target, L.source]
  ring

-- Compactness here is a literal original-packet postcondition. Extracting it
-- does not strengthen the broad witness or assert any neat-boundary property.
private theorem original_packet_K_isCompact
    (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
    (w : ClassicalSliceWitness.{u} (targetKnot m))
    (P : BallSafeChosenPacket m hm h2 w) : IsCompact P.K := by
  have h := P.facts
  unfold ballSafePacketFacts at h
  rcases h with ⟨hBoundary,hBasis,hBasisSmooth,
    hJSmooth,hJF,hJS,hJzero,hJder,
    hUopen,hUaxis,hJinj,hDelta,hDeltaF,hDeltaS,
    hTcompact,hTU,hTembed,hAopen,hAaxis,hAT,hAembed,
    hVopen,hVaxis,hVA,hVder,
    hVgopen,hVgaxis,hVgV,hCaptureF,hCaptureS,hVgder,
    hKappa,hKappaF,hKappaS,hTau,hTauDelta,hTauF,hTauS,hTauKappa,
    hcSmooth,hcInj,hcBounds,hcSum,hcFirst,hcSecond,hcDer,hcFirstIff,hcSecondIff,
    hcFirstDer,hcSecondDer,hcFval,hcSval,hGraph,
    hHball,hHstrict,hHbefore,hHafter,hHSmooth,hHinj,hHimmersion,
    hAcompact,hFSmooth,hFembed,hFimmersion,
    hKcompact,hSigmaCompact,hiSigma,hjF,hjS,hjA,hjFvalue,hjSvalue,hjAvalue,hBall⟩
  exact hKcompact

/-- The actual original physical complement is open and path connected.
Nonemptiness follows from compactness of SAME P.K and noncompactness of E4.
Every connecting path is supplied by accepted actual geometric path avoidance
applied to an actual ambient straight segment. -/
theorem ball_safe_packet_actual_complement_open_pathConnected :
    ∀ (e : (Plane × Plane) ≃L[ℝ] SphereChart.E4)
      (c : Plane ≃L[ℝ] ℂ)
      (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
      (w : ClassicalSliceWitness.{u} (targetKnot m))
      (P : BallSafeChosenPacket m hm h2 w),
      IsOpen P.Kᶜ ∧ IsPathConnected P.Kᶜ := by
  intro e c m hm h2 w P
  classical
  refine ⟨(ball_safe_packet_actual_closed_K m hm h2 w P).isOpen_compl, ?_⟩
  have hne : P.K ≠ Set.univ := (original_packet_K_isCompact m hm h2 w P).ne_univ
  have hnonempty : (P.Kᶜ).Nonempty := by
    by_contra hempty
    apply hne
    apply Set.eq_univ_of_forall
    intro x
    by_contra hx
    exact hempty ⟨x,hx⟩
  apply isPathConnected_iff.mpr
  refine ⟨hnonempty, ?_⟩
  intro x hx y hy
  let i : C(SphereChart.E4, ULift.{u} ↥(Set.univ : Set SphereChart.E4)) :=
    ⟨(fun z => ULift.up ⟨z, Set.mem_univ z⟩),
      continuous_uliftUp.comp (continuous_id.subtype_mk (fun z => Set.mem_univ z))⟩
  obtain ⟨q, _hq⟩ := ball_safe_packet_actual_geometric_path_avoidance.{u}
    e c m hm h2 w P Set.univ isOpen_univ (i x) (i y) hx hy
      ((Path.segment x y).map i.continuous)
  let j : C({z : ULift.{u} ↥(Set.univ : Set SphereChart.E4) | z.down.val ∉ P.K},
      SphereChart.E4) :=
    ⟨(fun z => z.val.down.val), continuous_subtype_val.comp
      (continuous_uliftDown.comp continuous_subtype_val)⟩
  exact ⟨q.map j.continuous, fun s => (q s).property⟩

private theorem exists_actual_open_subset_circle_homology_period
    {V : Set SphereChart.E4} (hV : IsOpen V) (hPC : IsPathConnected V)
    (mu : H1Z (PhysicalCarrier.{u} V) →ₗ[ℤ] ℤ) :
    ∃ F : C(PhysicalCarrier.{u} V, AddCircle (1 : ℝ)),
      ∀ (x : PhysicalCarrier.{u} V) (gamma : Path x x) (Gamma : C(I, ℝ)),
        (∀ s, (Gamma s : AddCircle (1 : ℝ)) = F (gamma s)) →
        Gamma 1 - Gamma 0 = (mu (loopClassZ gamma) : ℝ) := by
  classical
  letI : PathConnectedSpace V := isPathConnected_iff_pathConnectedSpace.mp hPC
  obtain ⟨x0, hx0⟩ := hPC.nonempty
  let b : PhysicalCarrier.{u} V := ULift.up ⟨x0,hx0⟩
  let chi := integerMonodromy mu b
  obtain ⟨phi,hsub,_hlocal,_hdiff,_htransition,_hperiod⟩ :=
    exists_actual_open_subset_circle_character hV hPC b chi
  let F : C(PhysicalCarrier.{u} V, AddCircle (1 : ℝ)) :=
    actualCircleMap hV hPC b chi phi hsub
  refine ⟨F, ?_⟩
  intro x gamma Gamma hGamma
  let eta : Path b x := (PathConnectedSpace.somePath b.down x.down).map continuous_uliftUp
  obtain ⟨L,hL,hdisplacement⟩ := conjugate_real_lift F eta gamma Gamma hGamma
  let delta : Path b b := eta.trans (gamma.trans eta.symm)
  have hb : F b = (L 0 : AddCircle (1 : ℝ)) := by
    simpa only [Path.source] using (hL 0).symm
  have hEq : L = actualCirclePathLift hV hPC b chi phi hsub delta (L 0) hb := by
    change L = (AddCircle.isCoveringMap_coe (1 : ℝ)).liftPath
      (F.comp delta.toContinuousMap) (L 0) _
    apply ((AddCircle.isCoveringMap_coe (1 : ℝ)).eq_liftPath_iff' _).mpr
    exact ⟨funext hL, rfl⟩
  have H := actualCirclePathLift_character hV hPC b chi phi hsub delta (L 0) hb
  rw [← hEq] at H
  change L 1 - L 0 = (mu (loopClassZ delta) : ℝ) at H
  rw [actual_loopClassZ_basepoint_transport eta gamma] at H
  exact hdisplacement.symm.trans H

/-- For EVERY original broad witness and EVERY SAME original packet, there is
ONE genuine circle map on the literal arbitrary-universe complement, retaining
SAME cSigma, hM, C, A, hZero and mu. Its actual real-lift period is the SAME mu
on EVERY loop at EVERY basepoint, so ALL included positive physical patch loops
have actual covering-lift period +1 under THAT SAME single F. -/
theorem ball_safe_packet_actual_single_circle_meridian_map :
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
                    (∀ (x : ULift.{u} {x : SphereChart.E4 // x ∉ P.K})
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
                          Gamma 1 - r = 1 := by
  intro e c m hm h2 w P
  obtain ⟨cSigma,hM,hiSmooth,hiImm,C,hCover,hMax,hPositive,A,hZero,hAgree,
      mu,rho,_hrho,hPatch⟩ :=
    ball_safe_packet_actual_global_meridian_monodromy e c m hm h2 w P
  letI : ChartedSpace Plane P.Sigma := cSigma
  letI : IsManifold (𝓡 2) ∞ P.Sigma := hM
  obtain ⟨hOpen,hPC⟩ := ball_safe_packet_actual_complement_open_pathConnected e c m hm h2 w P
  obtain ⟨F,hF⟩ := exists_actual_open_subset_circle_homology_period hOpen hPC mu
  refine ⟨cSigma,hM,hiSmooth,hiImm,C,hCover,hMax,hPositive,A,hZero,hAgree,mu,F,hF,?_⟩
  intro p a D
  refine ⟨(hPatch p a D).1, ?_⟩
  let gamma := (liftedPatchPositiveLoop.{u} c (A p).E P.K (hZero p) a D).map
    (globalPuncturedPatchInclusion.{u} c (A p).E P.K a D).continuous
  have hnorm : mu (loopClassZ gamma) = 1 := by
    dsimp only [gamma]
    rw [← loopClassZ_map]
    exact (hPatch p a D).1
  dsimp only
  intro r hr
  let Gamma := (AddCircle.isCoveringMap_coe (1 : ℝ)).liftPath
    (F.comp gamma.toContinuousMap) r hr
  have hstart : Gamma 0 = r :=
    (AddCircle.isCoveringMap_coe (1 : ℝ)).liftPath_zero _ _ _
  have hLift (s : I) : (Gamma s : AddCircle (1 : ℝ)) = F (gamma s) :=
    congr_fun ((AddCircle.isCoveringMap_coe (1 : ℝ)).liftPath_lifts
      (F.comp gamma.toContinuousMap) r hr) s
  refine ⟨hstart,hLift,?_⟩
  have H := hF _ gamma Gamma hLift
  calc
    Gamma 1 - r = Gamma 1 - Gamma 0 := by rw [hstart]
    _ = (mu (loopClassZ gamma) : ℝ) := H
    _ = 1 := by exact_mod_cast hnorm

end KnotHolonomy.ProofExecution20261021.Task0304ActualPacketCircleMeridianMap
