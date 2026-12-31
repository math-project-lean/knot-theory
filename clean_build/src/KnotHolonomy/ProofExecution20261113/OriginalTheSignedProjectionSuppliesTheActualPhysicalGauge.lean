import KnotHolonomy.ProofExecution20261113.OriginalTheActualAmbientCoverHasNonzeroColumnGerms
import KnotHolonomy.ProofExecution20261113.OriginalOneGlobalUnitColumnHasTheCommonParallelForm

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 64000
set_option synthInstance.maxHeartbeats 3000000
set_option maxHeartbeats 230000000
set_option linter.style.haveILetI false
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff Manifold Bundle Matrix InnerProductSpace BigOperators

open KnotHolonomy.ProofExecution20261113.OriginalTwoOuterColumnsShareTheActualDeterminantFrame
open KnotHolonomy.ProofExecution20261113.OriginalTheSignedAxesSupplyTheSameColumnCurvature
open KnotHolonomy.ProofExecution20261113.OriginalTwoOrderedScalarRowsGiveOneLocalRelativePotential
open KnotHolonomy.ProofExecution20261113.OriginalTheActualAmbientCoverHasNonzeroColumnGerms

open KnotHolonomy.ProofExecution20261113.OriginalOneGlobalUnitColumnHasTheCommonParallelForm
open private ColumnFrame.smoothBasis ColumnFrame.basisNorm ColumnFrame.expand
  ColumnFrame.smoothCoord ColumnFrame.smoothScale ColumnFrame.smooth_iff from
  KnotHolonomy.ProofExecution20261113.OriginalTwoOuterColumnsShareTheActualDeterminantFrame
open private connection_add signed_axis first_column_solution from
  KnotHolonomy.ProofExecution20261113.OriginalTheSignedAxesSupplyTheSameColumnCurvature
open private explicit_diagonal all_projected_columns principal_estimate from
  KnotHolonomy.ProofExecution20261113.OriginalTheActualAmbientCoverHasNonzeroColumnGerms

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSignedProjectionSuppliesTheActualPhysicalGauge

universe u

variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}

/-- The second column is fixed once the first column is a unit vector. -/
private def couple (a b : ℂ) : SU2Model :=
  a • EuclideanSpace.basisFun (Fin 2) ℂ 0 + b • EuclideanSpace.basisFun (Fin 2) ℂ 1

private theorem couple₀ (a b : ℂ) : couple a b 0 = a := by
  simp [couple,EuclideanSpace.basisFun_apply,PiLp.smul_apply,PiLp.add_apply,
    PiLp.single_eq_of_ne]

private theorem couple₁ (a b : ℂ) : couple a b 1 = b := by
  simp [couple,EuclideanSpace.basisFun_apply,PiLp.smul_apply,PiLp.add_apply,
    PiLp.single_eq_of_ne]

private theorem model_ext {u v : SU2Model} (h₀ : u 0 = v 0) (h₁ : u 1 = v 1) : u = v := by
  apply PiLp.ext
  intro i
  fin_cases i
  · exact h₀
  · exact h₁

private def spin (x y : SU2Model) : SU2Model := couple
  (y 0 * x 0 - y 1 * starRingEnd ℂ (x 1)) (y 0 * x 1 + y 1 * starRingEnd ℂ (x 0))

private def unspin (x y : SU2Model) : SU2Model := couple
  (y 0 * starRingEnd ℂ (x 0) + y 1 * starRingEnd ℂ (x 1)) (x 0 * y 1 - x 1 * y 0)

private def wedge (x y : SU2Model) : ℂ := x 0 * y 1 - x 1 * y 0

private theorem model_inner (x y : SU2Model) : ⟪x,y⟫_ℂ =
    y 0 * starRingEnd ℂ (x 0) + y 1 * starRingEnd ℂ (x 1) := by
  rw [PiLp.inner_apply,Fin.sum_univ_two,RCLike.inner_apply,RCLike.inner_apply]

private theorem unspin_pair (x y : SU2Model) :
    unspin x y = couple ⟪x,y⟫_ℂ (wedge x y) := by rw [model_inner]; rfl

private theorem spin_one (x : SU2Model) : spin x (EuclideanSpace.basisFun (Fin 2) ℂ 0) = x := by
  apply model_ext <;>
    simp [spin,couple₀,couple₁,EuclideanSpace.basisFun_apply,PiLp.single_eq_of_ne]

private theorem model_unit {x : SU2Model} (h : ‖x‖ = 1) :
    x 0 * starRingEnd ℂ (x 0) + x 1 * starRingEnd ℂ (x 1) = 1 := by
  rw [← model_inner,inner_self_eq_norm_sq_to_K,h,RCLike.ofReal_one,one_pow]

private theorem spin_unspin (x : SU2Model) (h : ‖x‖ = 1) (y : SU2Model) :
    spin x (unspin x y) = y := by
  have he := model_unit h
  apply model_ext
  · simp only [spin,unspin,couple₀,couple₁]
    linear_combination y 0 * he
  · simp only [spin,unspin,couple₀,couple₁]
    linear_combination y 1 * he

private theorem unspin_spin (x : SU2Model) (h : ‖x‖ = 1) (y : SU2Model) :
    unspin x (spin x y) = y := by
  have he := model_unit h
  apply model_ext
  · simp only [spin,unspin,couple₀,couple₁]
    linear_combination y 0 * he
  · simp only [spin,unspin,couple₀,couple₁]
    linear_combination y 1 * he

private theorem spin_inner (x : SU2Model) (h : ‖x‖ = 1) (y z : SU2Model) :
    ⟪spin x y,spin x z⟫_ℂ = ⟪y,z⟫_ℂ := by
  have he := model_unit h
  simp only [model_inner,spin,couple₀,couple₁,map_sub,map_add,map_mul,starRingEnd_self_apply]
  linear_combination
    (z 0 * starRingEnd ℂ (y 0) + z 1 * starRingEnd ℂ (y 1)) * he

private theorem spin_wedge (x : SU2Model) (h : ‖x‖ = 1) (y z : SU2Model) :
    wedge (spin x y) (spin x z) = wedge y z := by
  have he := model_unit h
  simp only [wedge,spin,couple₀,couple₁]
  linear_combination (y 0 * z 1 - y 1 * z 0) * he

private def spinEquiv (x : SU2Model) (h : ‖x‖ = 1) : SU2Model ≃L[ℂ] SU2Model :=
  LinearEquiv.toContinuousLinearEquiv
    ({ toFun := spin x
       invFun := unspin x
       left_inv := unspin_spin x h
       right_inv := spin_unspin x h
       map_add' := by
         intro a b
         apply model_ext <;> simp only [spin,couple₀,couple₁,PiLp.add_apply] <;> ring
       map_smul' := by
         intro a b
         change spin x (a • b) = a • spin x b
         apply model_ext <;>
           simp only [spin,couple₀,couple₁,PiLp.smul_apply,smul_eq_mul] <;> ring
     } : SU2Model ≃ₗ[ℂ] SU2Model)

private theorem spin_smooth :
    ContDiff ℝ ∞ (fun z : SU2Model × SU2Model => spin z.1 z.2) ∧
    ContDiff ℝ ∞ (fun z : SU2Model × SU2Model => unspin z.1 z.2) := by
  have hx (i : Fin 2) : ContDiff ℝ ∞ (fun z : SU2Model × SU2Model => z.1 i) :=
    ((EuclideanSpace.proj i : SU2Model →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp contDiff_fst
  have hy (i : Fin 2) : ContDiff ℝ ∞ (fun z : SU2Model × SU2Model => z.2 i) :=
    ((EuclideanSpace.proj i : SU2Model →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp contDiff_snd
  have hc (i : Fin 2) : ContDiff ℝ ∞
      (fun z : SU2Model × SU2Model => starRingEnd ℂ (z.1 i)) :=
    Complex.conjCLE.contDiff.comp (hx i)
  have hb (i : Fin 2) : ContDiff ℝ ∞ (fun _ : SU2Model × SU2Model =>
      EuclideanSpace.basisFun (Fin 2) ℂ i) := contDiff_const
  unfold spin unspin couple
  constructor
  · exact ((((hy 0).mul (hx 0)).sub ((hy 1).mul (hc 1))).smul (hb 0)).add
      ((((hy 0).mul (hx 1)).add ((hy 1).mul (hc 0))).smul (hb 1))
  · exact ((((hy 0).mul (hc 0)).add ((hy 1).mul (hc 1))).smul (hb 0)).add
      ((((hx 0).mul (hy 1)).sub ((hx 1).mul (hy 0))).smul (hb 1))

variable {E : FramedSU2Bundle.{u} d G}

/-- Actual smooth total maps, in both directions. -/
private theorem gauge_with_given_first_column (C : ColumnFrame E)
    (s : SectionOf E) (hs : Smooth s) (hn : ∀ q, ‖s q‖ = 1) :
    ∃ g : ASDConfiguration.SmoothGauge E, ∀ q, g.map q (C.basisSection 0 q) = s q := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let x : ASDGeometry.Complement G → SU2Model := fun q => C.read q (s q)
  have hx (q : ASDGeometry.Complement G) : ‖x q‖ = 1 :=
    ((C.read q).norm_map _).trans (hn q)
  let g (q : ASDGeometry.Complement G) : E.Fiber q ≃L[ℂ] E.Fiber q :=
    ((C.read q).toContinuousLinearEquiv.trans (spinEquiv (x q) (hx q))).trans
      (C.read q).symm.toContinuousLinearEquiv
  have hg (q : ASDGeometry.Complement G) (v : E.Fiber q) :
      C.read q (g q v) = spin (x q) (C.read q v) :=
    (C.read q).apply_symm_apply _
  have htotal (f : SU2Model × SU2Model → SU2Model) (h : ContDiff ℝ ∞ f) :
      ContMDiff ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
        (fun z : TotalSpace SU2Model E.Fiber =>
          (⟨z.proj,(C.read z.proj).symm (f (x z.proj,C.read z.proj z.snd))⟩ :
            TotalSpace SU2Model E.Fiber)) :=
    C.backward.comp (C.forward.fst.prodMk (h.contMDiff.comp
      ((((ColumnFrame.smooth_iff C s).mp hs).comp C.forward.fst).prodMk_space C.forward.snd)))
  refine ⟨{ map := g
            hermitian := ?_
            determinant := ?_
            smooth := htotal _ spin_smooth.1
            inverse_smooth := htotal _ spin_smooth.2 },?_⟩
  · intro q a b
    change ⟪g q a,g q b⟫_ℂ = ⟪a,b⟫_ℂ
    rw [← (C.read q).inner_map_map (g q a) (g q b),hg,hg,spin_inner _ (hx q),
      LinearIsometryEquiv.inner_map_map]
  · intro q a b
    rw [C.determinant,C.determinant,hg,hg]
    exact spin_wedge _ (hx q) _ _
  · intro q
    change g q (C.basisSection 0 q) = s q
    apply (C.read q).injective
    rw [hg,ColumnFrame.basisSection,LinearIsometryEquiv.apply_symm_apply,spin_one]

private theorem orthogonal_first_column_read (C : ColumnFrame E) (q : ASDGeometry.Complement G)
    (x y z : E.Fiber q) (hn : ‖x‖ = 1)
    (hi : ⟪x,y⟫_ℂ = ⟪x,z⟫_ℂ) (hd : E.Determinant q x y = E.Determinant q x z) : y = z := by
  have he : unspin (C.read q x) (C.read q y) = unspin (C.read q x) (C.read q z) := by
    rw [unspin_pair,unspin_pair,LinearIsometryEquiv.inner_map_map,
      LinearIsometryEquiv.inner_map_map,hi]
    rw [C.determinant,C.determinant] at hd
    exact congrArg (couple ⟪x,z⟫_ℂ) hd
  have h := congrArg (spin (C.read q x)) he
  have hx : ‖C.read q x‖ = 1 := ((C.read q).norm_map _).trans hn
  rw [spin_unspin _ hx,spin_unspin _ hx] at h
  exact (C.read q).injective h

private theorem basis_is_special (C : ColumnFrame E) (q : ASDGeometry.Complement G) :
    E.Hermitian q (C.basisSection 0 q) (C.basisSection 1 q) = 0 ∧
    E.Determinant q (C.basisSection 0 q) (C.basisSection 1 q) = 1 := by
  constructor
  · change ⟪C.basisSection 0 q,C.basisSection 1 q⟫_ℂ = 0
    rw [← (C.read q).inner_map_map,model_inner]
    simp [ColumnFrame.basisSection,EuclideanSpace.basisFun_apply,PiLp.single_eq_of_ne]
  · rw [C.determinant]
    simp [ColumnFrame.basisSection,EuclideanSpace.basisFun_apply,PiLp.single_eq_of_ne]

private theorem determinant_scalars (C : ColumnFrame E) (q : ASDGeometry.Complement G)
    (x y : E.Fiber q) (a : ℂ) :
    E.Determinant q (a • x) y = a * E.Determinant q x y ∧
    E.Determinant q x (a • y) = a * E.Determinant q x y := by
  constructor <;>
    simp only [C.determinant,map_smul,PiLp.smul_apply,smul_eq_mul] <;> ring

private theorem second_column_equation (C : ColumnFrame E) (A : Connection E)
    (r : Coefficient G) (s t : SectionOf E) (hs : Smooth s) (ht : Smooth t)
    (hn : ∀ q, ‖s q‖ = 1)
    (ho : ∀ q, E.Hermitian q (s q) (t q) = 0 ∧ E.Determinant q (s q) (t q) = 1)
    (hp : parallelWith A r s) : parallelWith A (-r) t := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  have hi : (fun q => E.Hermitian q (s q) (t q)) = fun _ => (0 : ℂ) :=
    funext fun q => (ho q).1
  have hd : (fun q => E.Determinant q (s q) (t q)) = fun _ => (1 : ℂ) :=
    funext fun q => (ho q).2
  intro q v
  change A.val.val t q v = (-r q v) • t q
  apply orthogonal_first_column_read C q _ _ _ (hn q)
  · have he := A.property.2.1 s t hs ht q v
    rw [hi,mvfderiv_const,zero_apply,hp] at he
    change 0 = ⟪r q v • s q,t q⟫_ℂ + ⟪s q,A.val.val t q v⟫_ℂ at he
    have h0 : ⟪s q,t q⟫_ℂ = 0 := (ho q).1
    rw [inner_smul_left,h0,mul_zero,zero_add] at he
    rw [inner_smul_right,h0,mul_zero]
    exact he.symm
  · have he := A.property.2.2 s t hs ht q v
    rw [hd,mvfderiv_const,zero_apply,hp,(determinant_scalars C q _ _ _).1,
      (ho q).2,mul_one] at he
    rw [(determinant_scalars C q _ _ _).2,(ho q).2,mul_one]
    linear_combination -he

private theorem from_basis_to_all_sections (C : ColumnFrame E) (A B : Connection E)
    (g : ASDConfiguration.SmoothGauge E)
    (h : ∀ i : Fin 2, ∃ r : Coefficient G, parallelWith B r (C.basisSection i) ∧
      parallelWith A r (fun q => g.map q (C.basisSection i q))) :
    ASDConfiguration.Intertwines E g B A := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro s hs q v
  let f (i : Fin 2) := fun p => C.coord i p (s p)
  let t (i : Fin 2) : SectionOf E := fun p => g.map p (C.basisSection i p)
  let u (i : Fin 2) : SectionOf E := fun p => f i p • C.basisSection i p
  let w (i : Fin 2) : SectionOf E := fun p => f i p • t i p
  have hf (i : Fin 2) : ContMDiff (𝓡 4) 𝓘(ℝ,ℂ) ∞ (f i) := ColumnFrame.smoothCoord C i s hs
  have ht (i : Fin 2) : Smooth (t i) := g.smooth.comp (ColumnFrame.smoothBasis C i)
  have hu (i : Fin 2) : Smooth (u i) := ColumnFrame.smoothScale C (f i) (C.basisSection i) (hf i) (ColumnFrame.smoothBasis C i)
  have hw (i : Fin 2) : Smooth (w i) := ColumnFrame.smoothScale C (f i) (t i) (hf i) (ht i)
  have hpair (i : Fin 2) : A.val.val (w i) q v = g.map q (B.val.val (u i) q v) := by
    obtain ⟨r,hr,hr'⟩ := h i
    have h₁ := A.property.1 (f i) (t i) (hf i) (ht i) q v
    have h₂ := B.property.1 (f i) (C.basisSection i) (hf i) (ColumnFrame.smoothBasis C i) q v
    rw [show A.val.val (t i) q v = r q v • t i q from hr' q v] at h₁
    rw [hr] at h₂
    change A.val.val (w i) q v = _ at h₁
    change B.val.val (u i) q v = _ at h₂
    rw [h₁,h₂,map_add,map_smul,map_smul,map_smul]
  have hrep : s = u 0 + u 1 := funext fun p => (ColumnFrame.expand C p (s p)).symm
  have hgrep : (fun p => g.map p (s p)) = w 0 + w 1 := by
    funext p
    change g.map p (s p) = f 0 p • t 0 p + f 1 p • t 1 p
    refine (congrArg (g.map p) (ColumnFrame.expand C p (s p)).symm).trans ?_
    rw [map_add,map_smul,map_smul]
  calc
    A.val.val (fun p => g.map p (s p)) q v
        = A.val.val (w 0) q v + A.val.val (w 1) q v := by
      rw [hgrep,connection_add A _ _ (hw 0) (hw 1)]
    _ = g.map q (B.val.val (u 0) q v + B.val.val (u 1) q v) := by
      rw [map_add,hpair,hpair]
    _ = g.map q (B.val.val (u 0 + u 1) q v) := by rw [connection_add B _ _ (hu 0) (hu 1)]
    _ = g.map q (B.val.val s q v) := by rw [← hrep]

private theorem gauge_of_equal_first_column_forms (C : ColumnFrame E) (A B : Connection E)
    (r : Coefficient G) (hb : parallelWith B r (C.basisSection 0))
    (s : SectionOf E) (hs : Smooth s) (hn : ∀ q, ‖s q‖ = 1) (ha : parallelWith A r s) :
    ASDConfiguration.SmoothGaugeEquivalent E B A := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  obtain ⟨g,hg⟩ := gauge_with_given_first_column C s hs hn
  let t : SectionOf E := fun q => g.map q (C.basisSection 1 q)
  have ht : Smooth t := g.smooth.comp (ColumnFrame.smoothBasis C 1)
  have hs' : (fun q => g.map q (C.basisSection 0 q)) = s := funext hg
  have ho (q : ASDGeometry.Complement G) :
      E.Hermitian q (s q) (t q) = 0 ∧ E.Determinant q (s q) (t q) = 1 := by
    dsimp [t]
    rw [← hg q,g.hermitian,g.determinant]
    exact basis_is_special C q
  refine ⟨g,from_basis_to_all_sections C A B g ?_⟩
  intro i
  fin_cases i
  · refine ⟨r,hb,?_⟩
    change parallelWith A r (fun q => g.map q (C.basisSection 0 q))
    rw [hs']
    exact ha
  · exact ⟨-r,second_column_equation C B r _ _ (ColumnFrame.smoothBasis C 0) (ColumnFrame.smoothBasis C 1)
      (ColumnFrame.basisNorm C 0) (basis_is_special C) hb,second_column_equation C A r s t hs ht hn ho ha⟩

theorem the_two_actual_connections_have_a_smooth_gauge :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    let E := S.bundle
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := E.bundle.normedFiber
    letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber
    letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology
    letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle
    letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    letI : MeasurableSpace P := borel P
    0 < ν → S.GeometryConditions →
    E.outer.baseSet = Set.univ →
    (∀ q (v w : SU2Model),
      inner ℂ (E.outer.symmL ℂ q v) (E.outer.symmL ℂ q w) = inner ℂ v w) →
    (∀ q (v w : SU2Model), E.bundle.determinant q
      ![E.outer.symmL ℂ q v,E.outer.symmL ℂ q w] = v 0*w 1 - v 1*w 0) →
    ∀ a b : ASDAdjoint.CovariantTensor E 1,
      ASDAdjoint.OrbifoldSmoothTensor E S.atlas 1 a →
      ASDAdjoint.OrbifoldSmoothTensor E S.atlas 1 b →
    ∀ (A B : Connection E) (F Z : ASDClosedGraph.TwoForm E),
      A.val.val = ASDAdjoint.addToConnection E S.reference.val.val a →
      B.val.val = ASDAdjoint.addToConnection E S.reference.val.val b →
      ASDClosedGraph.CurvatureRepresents E A.val.val F →
      ASDClosedGraph.CurvatureRepresents E B.val.val Z →
    ∀ (N J : Axis E),
      (∀ (q : P) (w : E.Fiber q),
        (E.outer (⟨q.val, ASDAdjoint.AdjointFiber.toEnd _ (J q 0) w⟩ :
          TotalSpace SU2Model E.AmbientFiber)).2 =
          Complex.I • ((2 : ℂ) •
            (((E.outer (⟨q.val, w⟩ : TotalSpace SU2Model E.AmbientFiber)).2 0) •
              EuclideanSpace.basisFun (Fin 2) ℂ 0) -
            (E.outer (⟨q.val, w⟩ : TotalSpace SU2Model E.AmbientFiber)).2)) →
      axisParallel N A → axisParallel J B →
      (∀ q, ‖N q 0‖ = 1 ∧ ‖J q 0‖ = 1) →
      (∀ (q : P) (w : E.Fiber q), axisMap N q (axisMap N q w) = -w) →
    ∀ ε : ℝ, (ε = 1 ∨ ε = -1) →
    ∀ c₀ : Completion.Ambient disk → ℝ, Continuous c₀ →
      (∀ s, c₀ (Completion.surfaceMap disk s) = 1) →
      (∀ q : P, c₀ q.val = ε * ⟪N q 0,J q 0⟫_ℝ) →
    let n : Axis E := fun q => ε • N q
    let projF : ASDClosedGraph.TwoForm E := fun q =>
      ((innerSL ℝ (n q 0)).smulRight (J q 0)).compContinuousAlternatingMap (F q)
    (∀ᵐ q ∂S.measure, projF q = Z q) →
    ASDConfiguration.SmoothGaugeEquivalent E B A := by
  intro K disk ν omega S G P E
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := E.bundle.normedFiber
  let _ := E.bundle.hermitianFiber
  let _ := E.bundle.realNormedFiber
  let _ := E.bundle.scalarTower
  let _ := E.bundle.totalTopology
  let _ := E.bundle.fiberBundle
  let _ := E.bundle.complexVectorBundle
  let _ := E.bundle.realVectorBundle
  let _ := E.bundle.smoothVectorBundle
  let _ : MeasurableSpace P := borel P
  intro hν hS ho hi hd a b hoa hob A B F Z hA hB hF hZ
    N J hJ hNA hJB hnJ hsq ε hε c₀ hc hs hp n projF hproj
  obtain ⟨R,hR,hD₀,hforward,hbackward,_⟩ :=
    original_outer_frame_has_both_actual_columns E ho hi hd
  let C : ColumnFrame E := ⟨R,hD₀,hforward,hbackward⟩
  have hC : ∀ (q : P) (w : E.Fiber q), C.read q w =
      (E.outer (⟨q.val,w⟩ : TotalSpace SU2Model E.AmbientFiber)).2 := hR
  have hj := explicit_diagonal C J hC hJ
  obtain ⟨hna,hn,hsq'⟩ := signed_axis C A N hNA (fun q => (hnJ q).1) hsq ε hε
  have hpair (q : P) : c₀ q.val = ⟪n q 0,J q 0⟫_ℝ := by
    change c₀ q.val = ⟪ε • N q 0,J q 0⟫_ℝ
    rw [real_inner_smul_left,hp]
  have hzj : ∀ᵐ q ∂S.measure, ∀ v : Fin 2 → Direction G q,
      Z q v = ⟪n q 0,F q v⟫_ℝ • J q 0 := by
    filter_upwards [hproj] with q hq
    intro v
    rw [← hq]
    rfl
  obtain ⟨hns,hfirst,hcols⟩ :=
    all_projected_columns S hS C A B n J F Z hF hZ hna hJB hn hsq' hj hzj
  have he := (first_column_solution C B J hJB hj).2
  obtain ⟨O,D,hO,haxis,hD,hbound⟩ :=
    principal_estimate C S.reference.val.val S.adjoint A B n J a b c₀ hc hs hpair
      hn (fun q => (hnJ q).2) he hA hB hna hfirst
  let r := columnForm C B
  have hcover := an_ambient_cover_with_actual_columns S hν a b hoa hob
    C A n r hns hcols O D hO haxis hD hbound
  obtain ⟨v,hv,hv₁,hvA⟩ := a_global_column_uses_the_common_parallel_form S C A B n r hns
    hfirst (ColumnFrame.smoothBasis C 0) (ColumnFrame.basisNorm C 0) hcover
  exact gauge_of_equal_first_column_forms C A B r hfirst v hv hv₁ hvA

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    let E := S.bundle
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := E.bundle.normedFiber
    letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber
    letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology
    letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle
    letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    letI : MeasurableSpace P := borel P
    0 < ν → S.GeometryConditions →
    E.outer.baseSet = Set.univ →
    (∀ q (v w : SU2Model),
      inner ℂ (E.outer.symmL ℂ q v) (E.outer.symmL ℂ q w) = inner ℂ v w) →
    (∀ q (v w : SU2Model), E.bundle.determinant q
      ![E.outer.symmL ℂ q v,E.outer.symmL ℂ q w] = v 0*w 1 - v 1*w 0) →
    ∀ a b : ASDAdjoint.CovariantTensor E 1,
      ASDAdjoint.OrbifoldSmoothTensor E S.atlas 1 a →
      ASDAdjoint.OrbifoldSmoothTensor E S.atlas 1 b →
    ∀ (A B : Connection E) (F Z : ASDClosedGraph.TwoForm E),
      A.val.val = ASDAdjoint.addToConnection E S.reference.val.val a →
      B.val.val = ASDAdjoint.addToConnection E S.reference.val.val b →
      ASDClosedGraph.CurvatureRepresents E A.val.val F →
      ASDClosedGraph.CurvatureRepresents E B.val.val Z →
    ∀ (N J : Axis E),
      (∀ (q : P) (w : E.Fiber q),
        (E.outer (⟨q.val, ASDAdjoint.AdjointFiber.toEnd _ (J q 0) w⟩ :
          TotalSpace SU2Model E.AmbientFiber)).2 =
          Complex.I • ((2 : ℂ) •
            (((E.outer (⟨q.val, w⟩ : TotalSpace SU2Model E.AmbientFiber)).2 0) •
              EuclideanSpace.basisFun (Fin 2) ℂ 0) -
            (E.outer (⟨q.val, w⟩ : TotalSpace SU2Model E.AmbientFiber)).2)) →
      axisParallel N A → axisParallel J B →
      (∀ q, ‖N q 0‖ = 1 ∧ ‖J q 0‖ = 1) →
      (∀ (q : P) (w : E.Fiber q), axisMap N q (axisMap N q w) = -w) →
    ∀ ε : ℝ, (ε = 1 ∨ ε = -1) →
    ∀ c₀ : Completion.Ambient disk → ℝ, Continuous c₀ →
      (∀ s, c₀ (Completion.surfaceMap disk s) = 1) →
      (∀ q : P, c₀ q.val = ε * ⟪N q 0,J q 0⟫_ℝ) →
    let n : Axis E := fun q => ε • N q
    let projF : ASDClosedGraph.TwoForm E := fun q =>
      ((innerSL ℝ (n q 0)).smulRight (J q 0)).compContinuousAlternatingMap (F q)
    (∀ᵐ q ∂S.measure, projF q = Z q) →
    ASDConfiguration.SmoothGaugeEquivalent E B A := the_two_actual_connections_have_a_smooth_gauge.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSignedProjectionSuppliesTheActualPhysicalGauge
