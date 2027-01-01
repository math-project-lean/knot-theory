import CT04OriginalFourCubeBlockCalibration
import Mathlib.Algebra.Module.Projective
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits Function Set DifferentialGeometry.Topology Convexity
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.ExceptionalPairing
open KnotHolonomy.ContractRevision20261026 NativeActualSourceLocalSquare NativeActualOriginalCubeChainTransport NativeActualRelativeTwoChainRepresentatives
open scoped BigOperators Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04OriginalTwoBlockIntegralProbe
open CT04OriginalFourCubeBlockCalibration CT01ActualPlaneCubeMark
abbrev OrderedPlane := EuclideanSpace ℝ (Fin 2)
abbrev twoSwap : Equiv.Perm (Fin 2) := Equiv.swap 0 1
section Projective
variable {X : Type} [TopologicalSpace X]
private theorem projective_projection_on_basis {R M N ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (B : Module.Basis ι R M) (q : M →ₗ[R] N) (sur : Surjective q) (S : Set ι)
    (ker : q.ker = Submodule.span R (B '' S)) : Module.Projective R N := by
  classical
  let D := B.constr R (fun σ => if σ ∈ S then 0 else B σ)
  have kill : q.ker ≤ D.ker := by
    rw [ker,Submodule.span_le]; rintro _ ⟨σ,hσ,rfl⟩
    change D (B σ) = 0; simp [D,hσ]
  have fix : q.comp D = q := by
    apply B.ext; intro σ; by_cases h : σ ∈ S
    · have hz : B σ ∈ q.ker := ker ▸ Submodule.subset_span (mem_image_of_mem B h)
      simp [D,h,LinearMap.mem_ker.mp hz]
    · simp [D,h]
  have sq : Surjective q := sur
  let rep := Function.surjInv sq
  have qr (v) : q (rep v) = v := Function.rightInverse_surjInv sq v
  have same (x y) (h : q x = q y) : D x = D y := by
    have z : x-y ∈ q.ker := by change q (x-y) = 0; rw [map_sub,h,sub_self]
    have w := LinearMap.mem_ker.mp (kill z)
    rwa [map_sub,sub_eq_zero] at w
  let sec : N →ₗ[R] M := {
    toFun := fun v => D (rep v)
    map_add' := fun v w => (same _ (rep v + rep w) (by simp [map_add,qr])).trans (map_add _ _ _)
    map_smul' := fun a v => (same _ (a • rep v) (by simp [map_smul,qr])).trans (map_smul _ _ _) }
  have eq : q.comp sec = LinearMap.id := by
    ext v; exact (LinearMap.congr_fun fix (rep v)).trans (qr v)
  let := Module.Free.of_basis B
  exact Module.Projective.of_split sec q eq
theorem original_relative_chains_projective (A : Set X) (n : ℕ) : Module.Projective ℤ ((integralRelativeChains A).X n) := by
  classical
  let B := integralSingularChainBasis n X
  let f := integralSingularChainMap (singularSubspaceInclusion A)
  let q := ((cokernel.π f).f n).hom
  let S : Set (integralSingularSimplex n X) := Set.ofPred (fun σ => range ((integralSingularSimplexEquiv n X) σ) ⊆ A)
  have ker : q.ker = Submodule.span ℤ (B '' S) := by
    calc
      q.ker = (f.f n).hom.range := by
        ext v
        exact chainCokernelπ_eq_zero_iff f n v
      _ = integralSingularChainsIn n A := (integralSingularChainsIn_eq_range n A).symm
      _ = _ := integralSingularChainsIn_eq_span_basis n A
  exact projective_projection_on_basis B q (chainCokernelπ_surjective f n) S ker
end Projective
section Extension
variable {R P Q T : Type*} [CommRing R] [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q] [AddCommGroup T] [Module R T]
private theorem split_kernel_projection {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module.Projective R N]
    (D : M →ₗ[R] N) (s : Surjective D) : ∃ pr : M →ₗ[R] D.ker, pr.comp D.ker.subtype = LinearMap.id := by
  obtain ⟨L,hL⟩ := Module.projective_lifting_property D (LinearMap.id : N →ₗ[R] N) s
  let sub := (LinearMap.id : M →ₗ[R] M) - L.comp D
  have z (x) : sub x ∈ D.ker := by
    change D (x-L (D x)) = 0
    rw [map_sub,show D (L (D x)) = D x from LinearMap.congr_fun hL _,sub_self]
  refine ⟨sub.codRestrict D.ker z,?_⟩
  ext x; change x.val - L (D x.val) = x.val
  rw [LinearMap.mem_ker.mp x.property,map_zero,sub_zero]
theorem integral_cycle_functional_extension [Module.Projective R Q] [Module.Projective R T] (d₂ : P →ₗ[R] Q) (d₁ : Q →ₗ[R] T)
    (sq : d₁.comp d₂ = 0) (s : Surjective d₁) (ex : ∀ v ∈ d₁.ker, ∃ w,d₂ w = v) (φ : d₂.ker →ₗ[R] R) :
    ∃ L : P →ₗ[R] R, ∀ w : d₂.ker, L w.val = φ w := by
  obtain ⟨pr,hpr⟩ := split_kernel_projection d₁ s
  let := Module.Projective.of_split d₁.ker.subtype pr hpr
  let A := d₂.codRestrict d₁.ker (fun x => LinearMap.congr_fun sq x)
  have sa : Surjective A := by intro v; obtain ⟨w,hw⟩ := ex v v.property; exact ⟨w,Subtype.ext hw⟩
  obtain ⟨r,hr⟩ := split_kernel_projection A sa
  have k : A.ker ≤ d₂.ker := fun x hx => congrArg Subtype.val (LinearMap.mem_ker.mp hx)
  let h := Submodule.inclusion k
  refine ⟨φ.comp (h.comp r),fun w => ?_⟩
  have z : w.val ∈ A.ker := Subtype.ext (LinearMap.mem_ker.mp w.property)
  have q := LinearMap.congr_fun hr (⟨w.val,z⟩ : A.ker)
  change φ (h (r w.val)) = φ w
  apply congrArg φ; apply Subtype.ext
  exact congrArg (fun y : A.ker => y.val) q
end Extension
theorem connected_relative_one_vanishes {X : Type} [TopologicalSpace X] [ContractibleSpace X] (A : Set X) [PathConnectedSpace A] :
    Subsingleton (integralRelativeHomology 1 A) := by
  let M := HomologicalComplex.homologyMap (integralSingularChainMap (singularSubspaceInclusion A)) 0
  let : IsIso M := integralSingularHomologyZeroMap_isIso _
  have inj : Injective M.hom := (ModuleCat.mono_iff_injective M).1 (by infer_instance)
  have eq := integralRelativeChainSequence_shortExact A
  have hz := (eq.homology_exact₁ 1 0 rfl)
  have zero (v : integralRelativeHomology 1 A) : M.hom ((integralRelativeConnecting 0 A) v) = 0 :=
    ConcreteCategory.congr_hom (show (eq.δ 1 0 rfl) ≫ M = 0 from eq.δ_comp 1 0 rfl) v
  exact ⟨fun v w => (integralRelativeConnecting_zero_injective A) (inj ((zero v).trans (zero w).symm))⟩
theorem actual_plane_low_exactness : Subsingleton (integralRelativeHomology 0 ({(0:OrderedPlane)}ᶜ)) ∧ Subsingleton (integralRelativeHomology 1 ({(0:OrderedPlane)}ᶜ)) := by
  have hd : 1 < Module.rank ℝ OrderedPlane := by rw [←Module.finrank_eq_rank]; norm_num [OrderedPlane]
  have : PathConnectedSpace ({(0:OrderedPlane)}ᶜ : Set OrderedPlane) := isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_compl_singleton_of_one_lt_rank hd 0)
  exact ⟨integralRelativeZero_subsingleton _,connected_relative_one_vanishes _⟩
abbrev planePointChains := integralRelativeChains ({(0:E2)}ᶜ)
abbrev planeTwoProj := ((integralRelativeChainSequence ({(0:E2)}ᶜ)).g.f 2).hom
theorem actual_plane_integral_cocycle :
    ∃ L : planePointChains.X 2 →ₗ[ℤ] ℤ, (∀ w, L ((planePointChains.d 3 2).hom w) = 0) ∧
      L (planeTwoProj (cubeChain 2 (originalPlaneCubeSimplex 0 1))) = 1 := by
  let C := planePointChains
  let := original_relative_chains_projective ({(0:E2)}ᶜ) 0
  let := original_relative_chains_projective ({(0:E2)}ᶜ) 1
  let : Subsingleton (C.sc 0).homology := actual_plane_low_exactness.1
  let : Subsingleton (C.sc 1).homology := actual_plane_low_exactness.2
  have ker (n : ℕ) (v : C.X (n+1)) : (C.d (n+1) n).hom v = 0 ↔ v ∈ (C.sc (n+1)).g.hom.ker := by
    change _ ↔ (C.dFrom (n+1)).hom v = 0
    rw [C.dFrom_eq (show (ComplexShape.down ℕ).Rel (n+1) n from rfl)]
    let e := C.xNextIso (show (ComplexShape.down ℕ).Rel (n+1) n from rfl)
    change _ ↔ e.inv.hom ((C.d (n+1) n).hom v) = 0
    constructor
    · intro h; rw [h,map_zero]
    · intro h; exact e.toLinearEquiv.symm.injective (h.trans (map_zero _).symm)
  have ran (n : ℕ) (v : C.X n) : (∃ w,(C.sc n).f.hom w = v) ↔ (∃ w,(C.d (n+1) n).hom w = v) := by
    change (∃ w,(C.dTo n).hom w = v) ↔ _
    let e := C.xPrevIso (show (ComplexShape.down ℕ).Rel (n+1) n from rfl)
    rw [C.dTo_eq (show (ComplexShape.down ℕ).Rel (n+1) n from rfl)]
    change (∃ w,(C.d (n+1) n).hom (e.hom.hom w) = v) ↔ _
    constructor
    · rintro ⟨w,h⟩; exact ⟨_,h⟩
    · rintro ⟨w,h⟩; exact ⟨e.inv.hom w,by rwa [show e.hom.hom (e.inv.hom w) = w from ConcreteCategory.congr_hom e.inv_hom_id w]⟩
  have sq : (C.d 1 0).hom.comp (C.d 2 1).hom = 0 := by ext w; exact ConcreteCategory.congr_hom (C.d_comp_d 2 1 0) w
  have sur : Surjective (C.d 1 0).hom := by
    intro v
    have hz : (C.sc 0).g.hom v = 0 := by
      change (C.d 0 ((ComplexShape.down ℕ).next 0)).hom v = 0
      rw [C.shape 0 _ (by change ¬ _ + 1 = 0; omega)]; rfl
    let z : (C.sc 0).g.hom.ker := ⟨v,hz⟩
    exact (ran _ _).1 ((moduleHomologyClass_eq_zero_iff _ z).1 (Subsingleton.elim _ _))
  have ex : ∀ v ∈ (C.d 1 0).hom.ker, ∃ w,(C.d 2 1).hom w = v := by
    intro v hv; let z : (C.sc 1).g.hom.ker := ⟨v,(ker 0 v).1 hv⟩
    exact (ran _ _).1 ((moduleHomologyClass_eq_zero_iff _ z).1 (Subsingleton.elim _ _))
  let I := Submodule.inclusion (show (C.d 2 1).hom.ker ≤ (C.sc 2).g.hom.ker from fun x hx => (ker 1 x).1 hx)
  let φ := orientedPlaneClock.toLinearMap.comp ((moduleHomologyClass (C.sc 2)).comp I)
  obtain ⟨L,h⟩ := integral_cycle_functional_extension (C.d 2 1).hom (C.d 1 0).hom sq sur ex φ
  refine ⟨L,?_,?_⟩
  · intro w
    let z : (C.d 2 1).hom.ker := ⟨(C.d 3 2).hom w,ConcreteCategory.congr_hom (C.d_comp_d 3 2 1) w⟩
    have h0 := (moduleHomologyClass_eq_zero_iff _ (I z)).2 ((ran 2 _).2 ⟨w,rfl⟩)
    exact (h z).trans ((congrArg orientedPlaneClock h0).trans (map_zero _))
  · let z := originalRelativeTwoCycle ({(0:E2)}ᶜ) (cubeChain 2 (originalPlaneCubeSimplex 0 1))
                (originalPlaneCubeChain_boundary_supported 0 1 (by norm_num))
    exact (h ⟨z.val,(ker 1 _).2 z.property⟩).trans literal_plane_cube_positive
def squareSimplex (π : Equiv.Perm (Fin 2)) := (integralSingularSimplexEquiv 2 _).symm (originalPlaneCubeSimplex 0 1 π)
def squareEdge (π : Equiv.Perm (Fin 2)) (i : Fin 3) := integralSimplexChain 1 (((TopCat.toSSet.obj (TopCat.of (V 2))).δ i) (squareSimplex π))
theorem square_chain_expansion : cubeChain 2 (originalPlaneCubeSimplex 0 1) =
  integralSimplexChain 2 (squareSimplex 1) - integralSimplexChain 2 (squareSimplex twoSwap) := by
  classical
  have hn : (1 : Equiv.Perm (Fin 2)) ≠ twoSwap := by
    intro h
    have h0 := DFunLike.congr_fun h (0:Fin 2)
    change (0:Fin 2) = Equiv.swap 0 1 0 at h0
    simp at h0
  have h : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1,twoSwap} := by
    symm; apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simp [hn,Fintype.card_perm]
  unfold cubeChain
  rw [h,Finset.sum_pair]
  · simp [squareSimplex,twoSwap,Equiv.Perm.sign_swap (by decide : (0:Fin 2) ≠ 1),sub_eq_add_neg]
  · exact hn
def actualPlaneProbe (L : planePointChains.X 2 →ₗ[ℤ] ℤ) (σ : RawTriangle) : ℤ := by
  classical
  exact if h : Continuous σ then L (planeTwoProj (integralSimplexChain 2 ((integralSingularSimplexEquiv 2 E2).symm ⟨σ,h⟩))) else 0
theorem actualPlaneProbe_on (L : planePointChains.X 2 →ₗ[ℤ] ℤ) (σ : C(StdSimplex ℝ (Fin 3),E2)) :
    actualPlaneProbe L σ = L (planeTwoProj (integralSimplexChain 2 ((integralSingularSimplexEquiv 2 E2).symm σ))) := by
  simp [actualPlaneProbe,σ.continuous]; rfl
theorem actualPlaneProbe_outside (L : planePointChains.X 2 →ₗ[ℤ] ℤ) (σ : RawTriangle) (o : ∀ t, σ t ≠ 0) : actualPlaneProbe L σ = 0 := by
  classical
  by_cases hc : Continuous σ
  · let A := ({(0:E2)}ᶜ : Set E2)
    let g : C(StdSimplex ℝ (Fin 3),A) := ⟨fun t => ⟨σ t,o t⟩,hc.subtype_mk _⟩
    let f := singularSubspaceInclusion A
    let s := (integralSingularSimplexEquiv 2 A).symm g
    have h : ((integralSingularChainMap f).f 2).hom (integralSimplexChain 2 s) = integralSimplexChain 2 ((integralSingularSimplexEquiv 2 E2).symm ⟨σ,hc⟩) := by
      rw [integralSimplexChain_map]; apply congrArg (integralSimplexChain 2)
      apply (integralSingularSimplexEquiv 2 E2).injective; apply ContinuousMap.ext; intro t;rfl
    simp only [actualPlaneProbe,dite_eq_left hc]
    rw [←h]; change L (((CategoryTheory.Limits.cokernel.π (integralSingularChainMap f)).f 2).hom _) = 0
    rw [(chainCokernelπ_eq_zero_iff _ _ _).2 ⟨_,rfl⟩,map_zero]
  · simp [actualPlaneProbe,hc]
theorem original_two_probe (L : planePointChains.X 2 →ₗ[ℤ] ℤ) : orderedTriangleValue (actualPlaneProbe L) =
    L (planeTwoProj (cubeChain 2 (originalPlaneCubeSimplex 0 1))) := by
  have h (b : Bool) : trueTriangle b = ⇑(originalPlaneCubeSimplex 0 1 (planePerm b)) := by
    funext t; simp [trueTriangle,originalPlaneCubeSimplex]
  rw [orderedTriangleValue,h,h,actualPlaneProbe_on,actualPlaneProbe_on,square_chain_expansion,map_sub,map_sub]
  rfl
theorem actual_four_probe_positive :
    ∃ L : planePointChains.X 2 →ₗ[ℤ] ℤ, (∀ w, L ((planePointChains.d 3 2).hom w) = 0) ∧
      (∑ u : Shuffle22Index, (blockSign u.2.1 * blockSign u.2.2 * shuffleSign22 u.1) *
        (actualPlaneProbe L (cube22Face u false) * actualPlaneProbe L (cube22Face u true))) = 1 := by
  obtain ⟨L,h,z⟩ := actual_plane_integral_cocycle
  exact ⟨L,h,by rw [actual_four_cube_AW_pairing _ _ (actualPlaneProbe_outside L),original_two_probe,z,mul_one]⟩

#print axioms actual_plane_integral_cocycle
#print axioms actualPlaneProbe_outside
#print axioms actual_four_probe_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04OriginalTwoBlockIntegralProbe
