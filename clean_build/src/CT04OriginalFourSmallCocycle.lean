import CT04OriginalTwoBlockIntegralProbe
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits Function Set DifferentialGeometry.Topology Convexity
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open scoped BigOperators Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04OriginalFourSmallCocycle
open CT04OriginalFourCubeBlockCalibration CT04OriginalTwoBlockIntegralProbe

def awFront (p q : ℕ) : ⦋p⦌ ⟶ ⦋p+q⦌ := SimplexCategory.mkHom
  ⟨fun i => ⟨i.val,by omega⟩,fun _ _ h => h⟩
def awBack (p q : ℕ) : ⦋q⦌ ⟶ ⦋p+q⦌ := SimplexCategory.mkHom
  ⟨fun i => ⟨p+i.val,by omega⟩,fun _ _ h => Nat.add_le_add_left h p⟩
abbrev simplex (X : TopCat.{0}) (k : ℕ) := (TopCat.toSSet.obj X).obj (Opposite.op ⦋k⦌)
section AW
def awSelect (X : TopCat.{0}) {n k : ℕ} (f : ⦋k⦌ ⟶ ⦋n⦌) (s : simplex X n) : simplex X k := (TopCat.toSSet.obj X).map f.op s
theorem awSelect_comp (X : TopCat.{0}) {n k j : ℕ} (f : ⦋k⦌ ⟶ ⦋n⦌) (g : ⦋j⦌ ⟶ ⦋k⦌) (s : simplex X n) : awSelect X g (awSelect X f s) = awSelect X (g ≫ f) s := ((TopCat.toSSet.obj X).map_comp_apply f.op g.op s).symm
variable {X : Type} [TopologicalSpace X]
def z22Val (L R : Chain 2 X →ₗ[ℤ] ℤ) (s : integralSingularSimplex 4 X) :=
    L (integralSimplexChain 2 (awSelect (TopCat.of X) (awFront 2 2) s)) *
    R (integralSimplexChain 2 (awSelect (TopCat.of X) (awBack 2 2) s))
def z22Cup (L R : Chain 2 X →ₗ[ℤ] ℤ) : Chain 4 X →ₗ[ℤ] ℤ :=
  (integralSingularChainBasis 4 X).constr ℤ (z22Val L R)
theorem z22Cup_simplex (L R : Chain 2 X →ₗ[ℤ] ℤ) (s : integralSingularSimplex 4 X) : z22Cup L R (integralSimplexChain 4 s) = z22Val L R s := by
  rw [←integralSingularChainBasis_apply];simp [z22Cup]
def zProbe (L : Chain 2 X →ₗ[ℤ] ℤ) {n : ℕ} (s : integralSingularSimplex n X) (f : ⦋2⦌ ⟶ ⦋n⦌) :=
    L (integralSimplexChain 2 (awSelect (TopCat.of X) f s))
theorem zProbe_tetra (L : Chain 2 X →ₗ[ℤ] ℤ) (hL : ∀ w, L (((integralSingularChains X).d 3 2).hom w) = 0) (s : integralSingularSimplex 5 X) (f : ⦋3⦌ ⟶ ⦋5⦌) :
    (∑ i : Fin 4, (-1:ℤ)^i.val * zProbe L s (SimplexCategory.δ i ≫ f)) = 0 := by
  have h := hL (integralSimplexChain 3 (awSelect (TopCat.of X) f s))
  rw [integralSimplexChain_boundary,map_sum] at h
  convert h using 1
  apply Finset.sum_congr rfl; intro i _
  rw [map_zsmul, zsmul_eq_mul]
  change _ * _ = _ * L (integralSimplexChain 2 (awSelect _ (SimplexCategory.δ i) (awSelect _ f s)))
  rw [awSelect_comp];rfl
theorem z22Cup_closed (L R : Chain 2 X →ₗ[ℤ] ℤ) (hL : ∀ w,L (((integralSingularChains X).d 3 2).hom w) = 0) (hR : ∀ w,R (((integralSingularChains X).d 3 2).hom w) = 0) (w : Chain 5 X) :
    z22Cup L R (((integralSingularChains X).d 5 4).hom w) = 0 := by
  suffices (z22Cup L R).comp ((integralSingularChains X).d 5 4).hom = 0 from LinearMap.congr_fun this w
  apply (integralSingularChainBasis 5 X).ext; intro s
  rw [integralSingularChainBasis_apply]
  change z22Cup L R (((integralSingularChains X).d 5 4).hom _) = 0
  rw [integralSimplexChain_boundary,map_sum]
  simp only [map_zsmul,z22Cup_simplex,zsmul_eq_mul]
  have ein (i : Fin 6) : z22Val L R (((TopCat.toSSet.obj (TopCat.of X)).δ i) s) =
      zProbe L s (awFront 2 2 ≫ SimplexCategory.δ i) * zProbe R s (awBack 2 2 ≫ SimplexCategory.δ i) := by
    unfold z22Val zProbe
    change L (integralSimplexChain _ (awSelect _ _ (awSelect _ _ s))) * R (integralSimplexChain _ (awSelect _ _ (awSelect _ _ s))) = _
    rw [awSelect_comp,awSelect_comp]
  simp only [ein]
  have l := zProbe_tetra L hL s (awFront 3 2)
  have r := zProbe_tetra R hR s (awBack 2 3)
  have hFront0 : awFront 2 2 ≫ SimplexCategory.δ (0 : Fin 6) = SimplexCategory.δ (0 : Fin 4) ≫ awFront 3 2 := by apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl
  have hBack0 : awBack 2 2 ≫ SimplexCategory.δ (0 : Fin 6) = awBack 3 2 := by apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl
  have hFront1 : awFront 2 2 ≫ SimplexCategory.δ (1 : Fin 6) = SimplexCategory.δ (1 : Fin 4) ≫ awFront 3 2 := by apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl
  have hBack1 : awBack 2 2 ≫ SimplexCategory.δ (1 : Fin 6) = awBack 3 2 := by apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl
  have hFront2 : awFront 2 2 ≫ SimplexCategory.δ (2 : Fin 6) = SimplexCategory.δ (2 : Fin 4) ≫ awFront 3 2 := by apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl
  have hBack2 : awBack 2 2 ≫ SimplexCategory.δ (2 : Fin 6) = awBack 3 2 := by apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl
  have hFront3 : awFront 2 2 ≫ SimplexCategory.δ (3 : Fin 6) = awFront 2 3 := by apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl
  have hBack3 : awBack 2 2 ≫ SimplexCategory.δ (3 : Fin 6) = SimplexCategory.δ (1 : Fin 4) ≫ awBack 2 3 := by apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl
  have hFront4 : awFront 2 2 ≫ SimplexCategory.δ (4 : Fin 6) = awFront 2 3 := by apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl
  have hBack4 : awBack 2 2 ≫ SimplexCategory.δ (4 : Fin 6) = SimplexCategory.δ (2 : Fin 4) ≫ awBack 2 3 := by apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl
  have hFront5 : awFront 2 2 ≫ SimplexCategory.δ (5 : Fin 6) = awFront 2 3 := by apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl
  have hBack5 : awBack 2 2 ≫ SimplexCategory.δ (5 : Fin 6) = SimplexCategory.δ (3 : Fin 4) ≫ awBack 2 3 := by apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl
  have qL : SimplexCategory.δ (3 : Fin 4) ≫ awFront 3 2 = awFront 2 3 := by apply SimplexCategory.Hom.ext;ext k;fin_cases k <;> rfl
  have qR : SimplexCategory.δ (0 : Fin 4) ≫ awBack 2 3 = awBack 3 2 := by apply SimplexCategory.Hom.ext;ext k;fin_cases k <;> rfl
  norm_num [Fin.sum_univ_succ] at l r ⊢
  rw [hFront0,hBack0,hFront1,hBack1,hFront2,hBack2,hFront3,hBack3,hFront4,hBack4,hFront5,hBack5]
  rw [qL] at l;rw [qR] at r
  linear_combination (zProbe R s (awBack 3 2)) * l + (zProbe L s (awFront 2 3)) * r
end AW
def blockProj (b : Bool) : C(V 4,V 2) :=
  ⟨fun x => WithLp.toLp 2 (fun i => x (lrAxis b i)),by fun_prop⟩
def physicalTwoProbe (L : planePointChains.X 2 →ₗ[ℤ] ℤ) (b : Bool) : Chain 2 (V 4) →ₗ[ℤ] ℤ :=
  L.comp (planeTwoProj.comp ((integralSingularChainMap (blockProj b)).f 2).hom)
theorem physicalTwoProbe_closed (L : planePointChains.X 2 →ₗ[ℤ] ℤ) (hl : ∀ w,L ((planePointChains.d 3 2).hom w) = 0) (b : Bool) (w : Chain 3 (V 4)) :
    physicalTwoProbe L b (((integralSingularChains _).d 3 2).hom w) = 0 := by
  let m := integralSingularChainMap (blockProj b) ≫ (integralRelativeChainSequence ({(0:V 2)}ᶜ)).g
  have eq := ConcreteCategory.congr_hom (m.comm 3 2) w
  exact (congrArg L eq.symm).trans (hl _)
def fourOriginal (π : Equiv.Perm (Fin 4)) := vertexMap (cubeVertex 4 π)
def awSelect22 (b : Bool) : ⦋2⦌ ⟶ ⦋4⦌ := if b then awBack 2 2 else awFront 2 2
theorem awSelect22_vertex (b : Bool) : ⇑(awSelect22 b).toOrderHom = aw22 b := by
  funext i; cases b <;> apply Fin.ext <;> dsimp [awSelect22,aw22,awFront,awBack]; omega
theorem physicalTwoProbe_readback (L : planePointChains.X 2 →ₗ[ℤ] ℤ) (u : Shuffle22Index) (b : Bool) :
    physicalTwoProbe L b (integralSimplexChain 2 (awSelect (TopCat.of (V 4)) (awSelect22 b) ((integralSingularSimplexEquiv 4 _).symm (fourOriginal (orderedBlock22 u))))) =
      actualPlaneProbe L (cube22Face u b) := by
  let σ := awSelect (TopCat.of (V 4)) (awSelect22 b) ((integralSingularSimplexEquiv 4 _).symm (fourOriginal (orderedBlock22 u)))
  let g := integralSingularSimplexMap 2 (blockProj b) σ
  have e : ⇑(integralSingularSimplexEquiv 2 _ g) = cube22Face u b := by
    funext t;ext i
    change cubeSimplexValue 4 _ (StdSimplex.map (awSelect22 b).toOrderHom t) (lrAxis b i) = _
    rw [awSelect22_vertex];exact cube22Face_four_readback _ _ _ _
  rw [←e,actualPlaneProbe_on,Equiv.symm_apply_apply]
  change L (planeTwoProj (((integralSingularChainMap (blockProj b)).f 2).hom (integralSimplexChain 2 σ))) = _
  rw [integralSimplexChain_map]
theorem actual_four_closed_cup_plus_one : ∃ Z : Chain 4 (V 4) →ₗ[ℤ] ℤ,
    (∀ w, Z (((integralSingularChains _).d 5 4).hom w) = 0) ∧ Z (cubeChain 4 fourOriginal) = 1 := by
  obtain ⟨L,cl,h⟩ := actual_four_probe_positive
  refine ⟨z22Cup (physicalTwoProbe L false) (physicalTwoProbe L true),
    z22Cup_closed _ _ (physicalTwoProbe_closed L cl false) (physicalTwoProbe_closed L cl true),?_⟩
  rw [original_four_cube_shuffle_expansion,map_sum]
  simp only [map_zsmul,zsmul_eq_mul,z22Cup_simplex,z22Val]
  convert h using 1
  apply Finset.sum_congr rfl;intro u _
  rw [←physicalTwoProbe_readback L u false,←physicalTwoProbe_readback L u true];rfl

def blockZero (b : Bool) := blockProj b ⁻¹' ({0} : Set (V 2))
theorem blockZero_closed (b : Bool) : IsClosed (blockZero b) := isClosed_singleton.preimage (blockProj b).continuous
theorem blockZero_inter : blockZero false ∩ blockZero true = {(0:V 4)} := by
  ext x; constructor
  · rintro ⟨hl,hr⟩
    change blockProj false x = 0 at hl; change blockProj true x = 0 at hr
    change x = 0
    ext i; fin_cases i
    · exact congrArg (fun z : V 2 => z 0) hl
    · exact congrArg (fun z : V 2 => z 1) hl
    · exact congrArg (fun z : V 2 => z 0) hr
    · exact congrArg (fun z : V 2 => z 1) hr
  · rintro rfl;exact ⟨rfl,rfl⟩
def fourClosedCup (L : planePointChains.X 2 →ₗ[ℤ] ℤ) := z22Cup (physicalTwoProbe L false) (physicalTwoProbe L true)
theorem faceProbe_vanishes_on_block (L : planePointChains.X 2 →ₗ[ℤ] ℤ) (b : Bool) (s : integralSingularSimplex 4 (V 4))
    (hs : ∀ t, blockProj b (integralSingularSimplexEquiv 4 (V 4) s t) ≠ 0) :
    physicalTwoProbe L b (integralSimplexChain 2 (awSelect (TopCat.of (V 4)) (awSelect22 b) s)) = 0 := by
  let σ := awSelect (TopCat.of (V 4)) (awSelect22 b) s
  let g := integralSingularSimplexMap 2 (blockProj b) σ
  let f := (integralSingularSimplexEquiv 2 (V 2)) g
  have h : ∀ t, f t ≠ 0 := fun t => hs (StdSimplex.map (awSelect22 b).toOrderHom t)
  have z := actualPlaneProbe_outside L f h
  rw [actualPlaneProbe_on,Equiv.symm_apply_apply] at z
  change L (planeTwoProj (((integralSingularChainMap (blockProj b)).f 2).hom (integralSimplexChain 2 σ))) = 0
  rw [integralSimplexChain_map];exact z
abbrev ambient4D := (TopCat.of (V 4)).smallSingularSubcomplex ![(blockZero false)ᶜ,(blockZero true)ᶜ]

theorem fourClosedCup_small_generator (L : planePointChains.X 2 →ₗ[ℤ] ℤ) (s : integralSingularSimplex 4 (V 4))
    (h : s ∈ ambient4D.obj _) :
    fourClosedCup L (integralSimplexChain 4 s) = 0 := by
  obtain ⟨i,hi⟩ := (TopCat.mem_smallSingularSubcomplex_iff (TopCat.of (V 4)) _ s).mp h
  unfold fourClosedCup; rw [z22Cup_simplex]; unfold z22Val
  fin_cases i
  · exact mul_eq_zero_of_left (faceProbe_vanishes_on_block L false s (fun t => hi (mem_range_self t))) _
  · exact mul_eq_zero_of_right _ (faceProbe_vanishes_on_block L true s (fun t => hi (mem_range_self t)))

abbrev CZ : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)
def small4 : SSetPair.{0} := MorphismProperty.Arrow.mk ambient4D.ι (by infer_instance)

theorem small4_descends (L : planePointChains.X 2 →ₗ[ℤ] ℤ) :
    ∃ Z : (small4.chainComplex CZ).X 4 →ₗ[ℤ] ℤ, ∀ v : Chain 4 (V 4),
      Z (((small4.chainComplexπ CZ).f 4).hom v) = fourClosedCup L v := by
  let F : (small4.right.chainComplex CZ).X 4 ⟶ ModuleCat.of ℤ ℤ := ModuleCat.ofHom (fourClosedCup L)
  have vanish : (SSet.chainComplexMap small4.hom CZ).f 4 ≫ F = 0 := by
    apply SSet.chainComplex_hom_ext
    intro t
    rw [← Category.assoc,SSet.ι_chainComplexMap_f,comp_zero]
    let s : integralSingularSimplex 4 (V 4) := small4.hom.app _ t
    have hs : s ∈ ambient4D.obj _ := t.property
    let H := small4.right.ιChainComplex (R:=CZ) s ≫ F
    have one : H.hom (ULift.up (1:ℤ)) = 0 := fourClosedCup_small_generator L s hs
    apply ModuleCat.hom_ext
    ext x
    change H.hom x = 0
    have ex : x = x.down • (ULift.up (1:ℤ) : ULift ℤ) := ULift.ext (by simp)
    calc
      _ = H.hom (x.down • (ULift.up (1:ℤ) : ULift ℤ)) := congrArg H.hom ex
      _ = 0 := by rw [map_zsmul,one,smul_zero]
  obtain ⟨g,hg⟩ := CokernelCofork.IsColimit.desc' (small4.isColimitCokernelCoforkChainComplexX CZ 4) F vanish
  exact ⟨g.hom,fun v => ConcreteCategory.congr_hom hg v⟩

/-- Closed normalized integral four-functional through the actual small
punctured denominator, on the same literal standard 24-simplex chain. -/
theorem original_four_small_cocycle_plus_one :
    ∃ Z : (small4.chainComplex CZ).X 4 →ₗ[ℤ] ℤ,
      (∀ v, Z (((small4.chainComplex CZ).d 5 4).hom v) = 0) ∧
      Z (((small4.chainComplexπ CZ).f 4).hom (cubeChain 4 fourOriginal)) = 1 := by
  obtain ⟨L,hL,hvalue⟩ := actual_four_probe_positive
  obtain ⟨Z,hZ⟩ := small4_descends L
  have hc : ∀ w : Chain 5 (V 4), fourClosedCup L (((integralSingularChains _).d 5 4).hom w) = 0 :=
    z22Cup_closed _ _ (physicalTwoProbe_closed L hL false) (physicalTwoProbe_closed L hL true)
  refine ⟨Z,?_,?_⟩
  · intro v
    have epi : Epi ((small4.chainComplexπ CZ).f 5) :=
      ⟨fun _ _ h => Cofork.IsColimit.hom_ext (small4.isColimitCokernelCoforkChainComplexX CZ 5) h⟩
    obtain ⟨w,rfl⟩ := (ModuleCat.epi_iff_surjective ((small4.chainComplexπ CZ).f 5)).mp epi v
    have hh := ConcreteCategory.congr_hom ((small4.chainComplexπ CZ).comm 5 4) w
    change ((small4.chainComplex CZ).d 5 4).hom (((small4.chainComplexπ CZ).f 5).hom w) =
      ((small4.chainComplexπ CZ).f 4).hom (((integralSingularChains _).d 5 4).hom w) at hh
    rw [hh,hZ,hc]
  · rw [hZ]
    unfold fourClosedCup
    rw [original_four_cube_shuffle_expansion,map_sum]
    simp only [map_zsmul,zsmul_eq_mul,z22Cup_simplex,z22Val]
    convert hvalue using 1
    apply Finset.sum_congr rfl
    intro u _
    rw [← physicalTwoProbe_readback L u false, ← physicalTwoProbe_readback L u true]
    rfl

#print axioms z22Cup_closed
#print axioms fourClosedCup_small_generator
#print axioms original_four_small_cocycle_plus_one
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04OriginalFourSmallCocycle
