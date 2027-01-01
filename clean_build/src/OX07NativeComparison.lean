import OX07NativeShuffle

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000
open Set CategoryTheory Manifold
open scoped Simplicial BigOperators Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.OX07
open SC24 Universal SC20Actual SC22 SC22R1
variable {M : Type} [TopologicalSpace M] (N : NativeAtlasData M) (I : OX04Input N)

theorem topCellEvaluation_diagonal (p : Fin 5) (a : InvariantForm N p.val)
    (b : InvariantForm N (4-p.val))
    (s : (nativeSSet N) _⦋4⦌) :
    topCellEvaluation N I 4 p a b s (diagonal 4) =
      simplexIntegral N I 4 s (topWedgeForm N p a b) := by
  let c : Universal.Cell := (List.range 5).map (fun j => (j,j))
  have hc : Valid 4 4 c := by decide
  have hm (right : Bool) : cellMap 4 4 c hc right = 𝟙 ⦋4⦌ := by
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext i
    fin_cases i <;> cases right <;> rfl
  change topCellEvaluation N I 4 p a b s (simplex c) = _
  rw [topCellEvaluation_valid N I 4 p a b s c hc]
  unfold realizeCell
  rw [hm false,hm true]
  simp only [op_id]
  erw [(nativeSSet N).map_id]
  exact topPairIntegral_diagonal N I p a b s

/-- The explicit cochain is integration over the same fixed universal
four-prism, on the original admissible degree-three chain object. -/
def prismCochain (p : Fin 5) (a : InvariantForm N p.val)
    (b : InvariantForm N (4-p.val)) : Cochain (nativeSSet N) 3 :=
  cochainOfValues (nativeSSet N) 3 (topPrismValue N I p a b)

def shuffleCochain (p : Fin 5) (a : InvariantForm N p.val)
    (b : InvariantForm N (4-p.val)) : Cochain (nativeSSet N) 4 :=
  cochainOfValues (nativeSSet N) 4
    (fun s => topCellEvaluation N I 4 p a b s (alexanderWhitneyDiagonal 4))

/-- The actual source wedge and the actual integral AW-shuffle chain
already differ by this explicit coboundary in all complementary degrees. -/
theorem prismCochain_coboundary (p : Fin 5) (a : InvariantForm N p.val)
    (b : InvariantForm N (4-p.val))
    (ha : Closed N a)
    (hb : Closed N b) :
    cochainD (nativeSSet N) 3 (prismCochain N I p a b) =
      integration N I 4 (topWedgeForm N p a b) -
        shuffleCochain N I p a b := by
  apply SC28ComplexPairing.cochain_ext_simplex
  intro s
  unfold cochainD
  erw [SC28ComplexPairing.simplexValue_boundary (nativeSSet N) 3]
  have h := universal_top_prism_integral N I p a b ha hb s
  rw [topCellEvaluation_diagonal N I p a b s] at h
  have hp (t : (nativeSSet N) _⦋3⦌) :
      simplexValue (nativeSSet N) 3 (prismCochain N I p a b) t =
        topPrismValue N I p a b t := cochainOfValues_generator _ _ _ _
  have hs : simplexValue (nativeSSet N) 4
      (shuffleCochain N I p a b) s =
        topCellEvaluation N I 4 p a b s (alexanderWhitneyDiagonal 4) :=
    cochainOfValues_generator _ _ _ _
  have hw := integration_generator N I 4 (topWedgeForm N p a b) s
  calc
    _ = ∑ i : Fin 5, (-1 : ℤ)^i.val • topPrismValue N I p a b
        ((nativeSSet N).map (SimplexCategory.δ i).op s) := by
      apply Finset.sum_congr rfl
      intro i _
      exact congrArg (fun z : ℂ => (-1 : ℤ)^i.val • z) (hp _)
    _ = _ := h.symm
    _ = _ := (congrArg₂ (fun u v : ℂ => u-v) hw hs).symm

theorem topCellEvaluation_shuffle_all (p : Fin 5)
    (a : InvariantForm N p.val) (b : InvariantForm N (4-p.val))
    (s : (nativeSSet N) _⦋4⦌) :
    topCellEvaluation N I 4 p a b s (alexanderWhitneyDiagonal 4) =
      simplexIntegral N I p.val (topFront (nativeSSet N) p s) a *
      simplexIntegral N I (4-p.val) (topBack (nativeSSet N) p s) b := by
  exact (topCellEvaluation_shuffle N I p a b s).trans
    (Euclidean.original_subset_forms_shuffle_integral_all p _ _
      (pullbackCoefficient_smooth N I p.val p.val _ a).continuousOn
      (pullbackCoefficient_smooth N I (4-p.val) (4-p.val) _ b).continuousOn)

theorem shuffleCochain_eq_cup (p : Fin 5)
    (a : InvariantForm N p.val) (b : InvariantForm N (4-p.val)) :
    shuffleCochain N I p a b = topAbsoluteCup (nativeSSet N) p
      (integration N I p.val a) (integration N I (4-p.val) b) := by
  apply SC28ComplexPairing.cochain_ext_simplex _ 4
  intro s
  have h0 : simplexValue (nativeSSet N) 4 (shuffleCochain N I p a b) s =
      topCellEvaluation N I 4 p a b s (alexanderWhitneyDiagonal 4) :=
    cochainOfValues_generator _ 4 _ s
  have h1 := integration_generator N I p.val a (topFront (nativeSSet N) p s)
  have h2 := integration_generator N I (4-p.val) b (topBack (nativeSSet N) p s)
  exact h0.trans ((topCellEvaluation_shuffle_all N I p a b s).trans
    ((congrArg₂ (fun u v : ℂ => u*v) h1 h2).symm.trans
      (topAbsoluteCup_simplex _ p _ _ s).symm))

/-- The actual invariant native wedge integration and actual AW product
differ by integration over the fixed original product prism. -/
theorem invariant_wedge_cup_coboundary (p : Fin 5)
    (a : InvariantForm N p.val) (b : InvariantForm N (4-p.val))
    (ha : Closed N a) (hb : Closed N b) :
    cochainD (nativeSSet N) 3 (prismCochain N I p a b) =
      integration N I 4 (topWedgeForm N p a b) -
        topAbsoluteCup (nativeSSet N) p
          (integration N I p.val a) (integration N I (4-p.val) b) := by
  rw [prismCochain_coboundary N I p a b ha hb,shuffleCochain_eq_cup]

theorem invariant_wedge_cup_on_cycle (p : Fin 5)
    (a : InvariantForm N p.val) (b : InvariantForm N (4-p.val))
    (ha : Closed N a) (hb : Closed N b)
    (z : ((nativeSSet N).chainComplex rationalCoeff).X 4)
    (hz : (((nativeSSet N).chainComplex rationalCoeff).d 4 3).hom z = 0) :
    (integration N I 4 (topWedgeForm N p a b)).hom z =
      (topAbsoluteCup (nativeSSet N) p
        (integration N I p.val a) (integration N I (4-p.val) b)).hom z := by
  apply sub_eq_zero.mp
  have h := ConcreteCategory.congr_hom (invariant_wedge_cup_coboundary N I p a b ha hb) z
  change (prismCochain N I p a b).hom
    ((((nativeSSet N).chainComplex rationalCoeff).d 4 3).hom z) = _ at h
  rw [hz,map_zero] at h
  exact h.symm

end KnotHolonomy.ContractRevision20261117.SourceForward0306.OX07

