import Std

namespace Cuts
abbrev Count := Nat → Nat
def mass (f : Count) (i t : Nat) := f (i+t) - f i
def Binary (f : Count) := f 0 = 0 ∧ ∀ i, f i ≤ f (i+1) ∧ f (i+1) ≤ f i + 1
def Balanced (f : Count) := ∀ i j t, mass f i t ≤ mass f j t + 1
def EventuallyPeriodic (f : Count) :=
  ∃ a d b : Nat, 0 < d ∧ ∀ i, a ≤ i → f (i+d) = f i + b
def Sturmian (f : Count) := Binary f ∧ Balanced f ∧ ¬ EventuallyPeriodic f

-- Length and the full prefix-count profile, extended constantly on the right.
abbrev Block := Nat × (Nat → Nat)
def block (f : Count) (i l : Nat) : Block := (l, fun t => mass f i (min t l))
def SquareAt (f : Count) (i l : Nat) :=
  ∃ h, 0 < h ∧ l = h+h ∧ mass f i h = mass f (i+h) h
def Inside (f : Count) (a n : Nat) (v : Block) :=
  ∃ i l, a ≤ i ∧ i+l ≤ a+n ∧ SquareAt f i l ∧ v = block f i l
def Rich (f : Count) :=
  ∃ C N : Nat, ∀ n, N ≤ n → ∀ a, ∃ vs : List Block,
    vs.Nodup ∧ (∀ v ∈ vs, Inside f a n v) ∧ n*n ≤ C*vs.length

structure Stage where
  p : Nat
  q : Nat
  lt : p < q
theorem qp (s : Stage) : 0 < s.q := Nat.zero_lt_of_lt s.lt
def bound (s : Stage) (r : Nat) := (r+2)*s.q
def scale (s : Stage) (r : Nat) := bound s r + 1
theorem big (s : Stage) (r : Nat) : r+2 ≤ bound s r :=
  Nat.le_mul_of_pos_right _ (qp s)

def next (s : Stage) (r : Nat) : Stage :=
  ⟨s.p * scale s r + 1, s.q * scale s r, by
    have h := Nat.mul_le_mul_right (scale s r) s.lt
    change (s.p+1)*_ ≤ _ at h
    rw [Nat.add_mul,Nat.one_mul] at h
    unfold scale at *
    have := big s r
    omega⟩

def stage : Nat → Stage
  | 0 => ⟨1,2,by decide⟩
  | r+1 => next (stage r) r
def val (s : Stage) (t : Nat) := t*s.p / s.q
def limitCount (t : Nat) := val (stage t) t
def horizon (r : Nat) := bound (stage r) r

theorem preserve (s : Stage) (r t : Nat) (h : t ≤ bound s r) :
    val (next s r) t = val s t := by
  let m := scale s r
  have lo := Nat.div_mul_le_self (t*s.p) s.q
  have hi := (Nat.div_lt_iff_lt_mul (qp s)).mp (Nat.lt_succ_self (t*s.p / s.q))
  have lo' := Nat.mul_le_mul_right m lo
  have hi' := Nat.mul_le_mul_right m hi
  change (t*s.p+1)*m ≤ (t*s.p/s.q+1)*s.q*m at hi'
  rw [Nat.add_mul,Nat.one_mul] at hi'
  have tm : t < m := Nat.lt_succ_of_le h
  change t * (s.p*m+1) / (s.q*m) = t*s.p / s.q
  rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc]
  apply Nat.div_eq_of_lt_le <;> rw [← Nat.mul_assoc] <;> omega

theorem grow (r : Nat) : horizon r ≤ horizon (r+1) := by
  apply Nat.mul_le_mul (by omega : r+2 ≤ r+1+2)
  exact Nat.le_mul_of_pos_right _ (Nat.succ_pos (bound (stage r) r))

theorem chain (t a b : Nat) (ab : a ≤ b) (h : t ≤ horizon a) :
    val (stage b) t = val (stage a) t ∧ t ≤ horizon b := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ab
  clear ab
  induction k with
  | zero => exact ⟨rfl,h⟩
  | succ k ih =>
    exact ⟨(preserve _ _ _ ih.2).trans ih.1, Nat.le_trans ih.2 (grow _)⟩

theorem stable (r t : Nat) (h : t ≤ horizon r) : limitCount t = val (stage r) t := by
  rcases Nat.le_total r t with l|l
  · exact (chain _ _ _ l h).1
  · exact (chain _ _ _ l (Nat.le_trans (by omega : t ≤ t+2) (big (stage t) t))).1.symm

theorem decompose (s : Stage) (i t : Nat) :
    val s (i+t) = (i*s.p % s.q + t*s.p) / s.q + val s i := by
  unfold val
  rw [Nat.add_mul]
  conv => lhs; rw [← Nat.mod_add_div (i*s.p) s.q, Nat.add_right_comm,
    Nat.add_mul_div_left _ _ (qp s)]

theorem band (s : Stage) (i t : Nat) :
    val s t ≤ mass (val s) i t ∧ mass (val s) i t ≤ val s t + 1 := by
  unfold mass
  rw [decompose,Nat.add_sub_cancel]
  have lo := Nat.div_le_div_right (Nat.le_add_left (t*s.p) (i*s.p%s.q)) (c:=s.q)
  have hi := Nat.div_le_div_right
    (Nat.add_le_add_right (Nat.le_of_lt (Nat.mod_lt (i*s.p) (qp s))) (t*s.p)) (c:=s.q)
  rw [Nat.add_comm s.q] at hi
  have hh := Nat.add_mul_div_left (t*s.p) 1 (qp s)
  rw [Nat.mul_one] at hh
  unfold val
  omega

theorem binary : Binary limitCount := by
  refine ⟨rfl,?_⟩
  intro i
  let s := stage i
  have h : i+2 ≤ horizon i := big _ _
  rw [stable i _ (by omega),stable i _ (by omega),decompose]
  have b := band s i 1
  have z : val s 1 = 0 := by unfold val; rw [Nat.one_mul]; exact Nat.div_eq_of_lt s.lt
  unfold mass at b
  rw [decompose,z] at b
  change val s i ≤ _ + val s i ∧ _ + val s i ≤ val s i + 1
  refine ⟨Nat.le_add_left _ _,?_⟩
  unfold s at *
  omega

theorem balanced : Balanced limitCount := by
  intro i j t
  let r := i+j+t
  have h : i+j+t+2 ≤ horizon r := big _ _
  unfold mass
  rw [stable r _ (by omega),stable r _ (by omega),stable r _ (by omega),stable r _ (by omega)]
  exact Nat.le_trans (band (stage r) i t).2 (Nat.add_le_add_right (band (stage r) j t).1 1)

theorem atGrid (r k : Nat) (h : k ≤ r+2) :
    limitCount (k*(stage r).q) = k*(stage r).p := by
  rw [stable r _ (Nat.mul_le_mul_right _ h)]
  unfold val
  rw [Nat.mul_right_comm,Nat.mul_div_cancel _ (qp _)]

theorem steps (a d b : Nat) (hp : ∀ i, a ≤ i → limitCount (i+d) = limitCount i + b)
    (x : Nat) (hx : a ≤ x) (k : Nat) :
    limitCount (x+k*d) = limitCount x + k*b := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,← Nat.add_assoc,hp _ (by omega),ih,Nat.succ_mul,Nat.add_assoc]

theorem slope (a d b : Nat) (hp : ∀ i, a ≤ i → limitCount (i+d) = limitCount i + b)
    (r : Nat) (hr : a+d ≤ r) : d*(stage r).p = (stage r).q*b := by
  have e := steps a d b hp (a*(stage r).q) (Nat.le_mul_of_pos_right _ (qp _)) (stage r).q
  rw [Nat.mul_comm (stage r).q d,← Nat.add_mul,atGrid r _ (by omega),
      atGrid r _ (by omega),Nat.add_mul] at e
  exact Nat.add_left_cancel e

theorem aperiodic : ¬ EventuallyPeriodic limitCount := by
  rintro ⟨a,d,b,hd,hp⟩
  let r := a+d
  have e := slope a d b hp r (by omega)
  have u := slope a d b hp (r+1) (by omega)
  let s := stage r
  let m := scale s r
  change d*(s.p*m+1) = s.q*m*b at u
  change d*s.p = s.q*b at e
  rw [Nat.mul_add,← Nat.mul_assoc,e,Nat.mul_right_comm s.q b m,Nat.mul_one] at u
  omega

theorem witness : Sturmian limitCount := ⟨binary,balanced,aperiodic⟩

def code (s : Stage) (l z : Nat) : Block :=
  (l, fun t => (z + min t l * s.p) / s.q)

theorem encode (r i l : Nat) (h : i+l ≤ horizon r) :
    block limitCount i l = code (stage r) l (i*(stage r).p % (stage r).q) := by
  unfold block code
  congr 1
  funext t
  unfold mass
  rw [stable r _ (by omega),stable r _ (by omega),decompose,Nat.add_sub_cancel]

def table (s : Stage) (n : Nat) :=
  (List.range n).flatMap fun j => (List.range s.q).map (code s (j+1))

theorem table_size (s : Stage) (n : Nat) : (table s n).length = n*s.q := by
  unfold table
  rw [List.length_flatMap]
  simp only [List.length_map,List.length_range,List.map_const']
  simp

theorem cap (r : Nat) (vs : List Block) (hn : vs.Nodup)
    (hi : ∀ v ∈ vs, Inside limitCount 0 (horizon r) v) :
    vs.length ≤ horizon r * (stage r).q := by
  rw [← table_size]
  apply hn.length_le_of_subset
  intro v hv
  obtain ⟨i,l,_,hl,⟨h,hh,he,_⟩,rfl⟩ := hi v hv
  refine List.mem_flatMap.mpr ⟨l-1,List.mem_range.mpr (by omega),?_⟩
  apply List.mem_map.mpr
  refine ⟨i*(stage r).p % (stage r).q,List.mem_range.mpr (Nat.mod_lt _ (qp _)),?_⟩
  rw [Nat.sub_add_cancel (by omega : 1 ≤ l),encode r i l (by omega)]

theorem notRich : ¬ Rich limitCount := by
  rintro ⟨C,N,h⟩
  let r := C+N
  have hr : C+N+2 ≤ horizon r := big _ _
  obtain ⟨vs,hn,hi,hl⟩ := h (horizon r) (by omega) 0
  have z := Nat.le_trans hl (Nat.mul_le_mul_left C (cap r vs hn hi))
  rw [Nat.mul_left_comm C] at z
  have sm : C*(stage r).q < horizon r :=
    Nat.mul_lt_mul_of_pos_right (by omega : C < r+2) (qp _)
  exact Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_left sm (by omega : 0 < horizon r)) z

theorem question_four : ¬ (∀ f, Sturmian f → Rich f) :=
  fun h => notRich (h _ witness)

-- Local part of the positive and equal-weight results.
variable {f : Count}
theorem mono (hf : Binary f) {x y : Nat} (h : x ≤ y) : f x ≤ f y := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => exact Nat.le_trans ih (hf.2 _).1

def good (f : Count) (i : Nat) := i%2 = 0 ∧ f i % 2 = 0
theorem square (hf : Binary f) (hb : Balanced f) {i j : Nat}
    (l : good f i) (r : good f j) (lt : i < j) : SquareAt f i (j-i) := by
  unfold good at *
  let h := (j-i)/2
  have e : i+h+h = j := by omega
  have x := hb i (i+h) h
  have y := hb (i+h) i h
  have u := mono hf (Nat.le_add_right i h)
  have v := mono hf (Nat.le_add_right (i+h) h)
  refine ⟨h,by omega,by omega,?_⟩
  unfold mass at *
  rw [e] at x y v ⊢
  omega

-- Period d iff the length-d count is constant through the interval.
def Per (f : Count) (x l d : Nat) :=
  ∀ i, x ≤ i → i+d ≤ x+l → mass f i d = mass f x d
def Rigid (f : Count) (x w m : Nat) :=
  ∀ d, 0 < d → d ≤ m → ¬ Per f x w d
def Hard (f : Count) (x m : Nat) := Rigid f x (2*m) m

theorem propagate (hf : Binary f) {x m p d : Nat}
    (hp : p ≤ m) (hd : d ≤ m) (pos : 0 < d)
    (a : Per f x (2*m) p) (b : Per f (x+1) (2*m) d) :
    Per f (x+1) (2*m) p := by
  intro i hi hi'
  rw [a (x+1) (by omega) (by omega)]
  by_cases he : i+p ≤ x+2*m
  · exact a i (by omega) he
  have u := a (i-d) (by omega) (by omega)
  have v := (b (i-d) (by omega) (by omega)).trans
    (b (i-d+p) (by omega) (by omega)).symm
  unfold mass at *
  rw [show i-d+d=i by omega, show i-d+p+d=i+p by omega] at v
  have u1 := mono hf (show i-d ≤ i by omega)
  have u2 := mono hf (show i-d+p ≤ i+p by omega)
  have u3 := mono hf (Nat.le_add_right (i-d) p)
  have u4 := mono hf (Nat.le_add_right i p)
  omega

theorem anchor (hf : Binary f) (ha : ¬ EventuallyPeriodic f) (m a : Nat) :
    ∃ x, a ≤ x ∧ Hard f x m := by
  classical
  apply Classical.byContradiction
  intro no
  have somePer : ∀ x, a ≤ x → ∃ p, 0 < p ∧ p ≤ m ∧ Per f x (2*m) p := by
    intro x hx
    apply Classical.byContradiction
    exact fun w => no ⟨x,hx,fun p hp u e => w ⟨p,hp,u,e⟩⟩
  obtain ⟨p,hp,u,e⟩ := somePer a (by omega)
  have all : ∀ k, Per f (a+k) (2*m) p ∧ mass f (a+k) p = mass f a p := by
    intro k
    induction k with
    | zero => exact ⟨e,rfl⟩
    | succ k ih =>
      obtain ⟨d,hd,v,g⟩ := somePer (a+k+1) (by omega)
      exact ⟨propagate hf u v hd ih.1 g,(ih.1 _ (by omega) (by omega)).trans ih.2⟩
  apply ha
  refine ⟨a,p,mass f a p,hp,?_⟩
  intro i hi
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [← (all k).2]
  unfold mass
  have := mono hf (Nat.le_add_right (a+k) p)
  omega

theorem collide (hf : Binary f) {i j x w l : Nat}
    (a : i < j) (b : j ≤ x) (c : x+w ≤ i+l)
    (he : block f i l = block f j l) : Per f x (w) (j-i) := by
  have z : ∀ k, x ≤ k → k ≤ x+w → mass f k (j-i) = mass f i (j-i) := by
    intro k hk hk'
    have u := congrArg (fun w : Block => w.2 (k-i)) he
    change mass f i (min (k-i) l) = mass f j (min (k-i) l) at u
    unfold mass at *
    rw [Nat.min_eq_left (by omega : k-i ≤ l),show i+(k-i)=k by omega,
        show j+(k-i)=k+(j-i) by omega] at u
    rw [show i+(j-i)=j by omega]
    have v := mono hf (show i ≤ k by omega)
    have ww := mono hf (show j ≤ k+(j-i) by omega)
    omega
  intro k hk hk'
  exact (z _ hk (by omega)).trans (z _ (by omega) (by omega)).symm

theorem separate (hf : Binary f) {x w m : Nat} (h : Rigid f x w m)
    {i j l t : Nat} (a : i ≤ x) (b : j ≤ x) (c : x+w ≤ i+l) (d : x+w ≤ j+t)
    (e : i ≤ j+m) (g : j ≤ i+m) (same : block f i l = block f j t) :
    i = j ∧ l = t := by
  have len : l = t := congrArg Prod.fst same
  subst t
  refine ⟨?_,rfl⟩
  rcases Nat.lt_trichotomy i j with r|r|r
  · exact False.elim (h (j-i) (by omega) (by omega) (collide hf r b c same))
  · exact r
  · exact False.elim (h (i-j) (by omega) (by omega) (collide hf r a d same.symm))

theorem variation (hf : Binary f) (ha : ¬ EventuallyPeriodic f) (a : Nat) :
    ∃ i, a ≤ i ∧ f (i+2) = f i + 1 := by
  apply Classical.byContradiction
  intro no
  apply ha
  refine ⟨a,1,mass f a 1,by omega,?_⟩
  intro i hi
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hi
  clear hi
  induction k with
  | zero =>
    unfold mass
    simp only [Nat.add_zero] at *
    have := hf.2 a
    omega
  | succ k ih =>
    have eq : f (a+k+2) ≠ f (a+k) + 1 := fun h => no ⟨_,by omega,h⟩
    have h1 := hf.2 (a+k)
    have h2 := hf.2 (a+k+1)
    change f (a+k+1) ≤ f (a+k+2) ∧ f (a+k+2) ≤ _ at h2
    change f (a+k+2) = f (a+k+1) + _
    omega

theorem lipschitz (hf : Binary f) {i j : Nat} (h : i ≤ j) : f j ≤ f i + (j-i) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction k with
  | zero => simp
  | succ k ih =>
    have := hf.2 (i+k)
    rw [← Nat.add_assoc]
    omega

def Dense (f : Count) (B : Nat) :=
  0 < B ∧ ∀ a, ∃ i, a ≤ i ∧ i < a+B ∧ good f i

theorem density (hs : Sturmian f) : ∃ B, Dense f B := by
  obtain ⟨hf,hb,ha⟩ := hs
  obtain ⟨i,_,e⟩ := variation hf ha 0
  obtain ⟨j,hj,g⟩ := variation hf ha (i+2)
  let k := j+2
  have h : 2 ≤ mass f 0 (2*k) ∧ mass f 0 (2*k) + 2 ≤ 2*k := by
    have a := lipschitz hf (Nat.zero_le i)
    have b := lipschitz hf hj
    have c := lipschitz hf (show j+2 ≤ 2*k by omega)
    have u := mono hf (Nat.zero_le i)
    have v := mono hf hj
    have w := mono hf (show j+2 ≤ 2*k by omega)
    unfold mass
    rw [Nat.zero_add]
    omega
  refine ⟨2*k+2,by omega,?_⟩
  intro a
  let z := a + a%2
  apply Classical.byContradiction
  intro no
  have odd : ∀ t, t ≤ k → f (z+2*t) % 2 = 1 := by
    intro t ht
    have bad : ¬ good f (z+2*t) := fun h => no ⟨_,by omega,by omega,h⟩
    unfold good at bad
    omega
  have step : ∀ t, t < k → mass f (z+2*t) 2 = mass f z 2 := by
    intro t ht
    have a0 := odd 0 (by omega)
    have a1 := odd 1 (by omega)
    have b0 := odd t (by omega)
    have b1 := odd (t+1) (by omega)
    rw [show z+2*0=z by omega] at a0
    rw [Nat.mul_one] at a1
    rw [show z+2*(t+1)=z+2*t+2 by omega] at b1
    have h1 := hb z (z+2*t) 2
    have h2 := hb (z+2*t) z 2
    unfold mass at *
    omega
  have telescope : ∀ t, t ≤ k → f (z+2*t) = f z + t * mass f z 2 := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      intro ht
      specialize ih (by omega)
      have st := step t (by omega)
      have u := mono hf (Nat.le_add_right (z+2*t) 2)
      rw [show z+2*(t+1)=z+2*t+2 by omega,Nat.succ_mul t]
      unfold mass at *
      omega
  have lo := hb 0 z (2*k)
  have hi := hb z 0 (2*k)
  have a0 := odd 0 (by omega)
  have a1 := odd 1 (by omega)
  rw [show z+2*0=z by omega] at a0
  rw [Nat.mul_one] at a1
  have b := lipschitz hf (Nat.le_add_right z 2)
  have cases : mass f z 2 = 0 ∨ mass f z 2 = 2 := by unfold mass; omega
  have t := telescope k (by omega)
  rcases cases with c|c <;> rw [c] at t <;> simp only [Nat.mul_zero, Nat.mul_two, Nat.add_zero] at t <;>
    unfold mass at * <;> omega

theorem enumerate (n : Nat) (v : Nat → Block)
    (h : ∀ i j, i < n → j < n → v i = v j → i = j) :
    ((List.range n).map v).Nodup := by
  unfold List.Nodup
  rw [List.pairwise_map,List.pairwise_iff_getElem]
  intro i j a b c
  rw [List.getElem_range,List.getElem_range]
  simp only [List.length_range] at a b
  exact fun e => Nat.ne_of_lt c (h i j a b e)

theorem selectors {B : Nat} (hd : Dense f B) (a : Nat) :
    ∃ u : Nat → Nat, (∀ i, a+i*B ≤ u i ∧ u i < a+(i+1)*B ∧ good f (u i)) ∧
      Function.Injective u := by
  have ex : ∀ i, ∃ z, a+i*B ≤ z ∧ z < a+(i+1)*B ∧ good f z := by
    intro i
    rw [Nat.succ_mul,← Nat.add_assoc]
    exact hd.2 _
  obtain ⟨u,hu⟩ := Classical.skolem.mp ex
  have inc : ∀ i j, i < j → u i < u j := by
    intro i j l
    have := Nat.mul_le_mul_right B (show i+1 ≤ j from l)
    have p := hu i
    have q := hu j
    omega
  refine ⟨u,hu,?_⟩
  intro i j eq
  rcases Nat.lt_trichotomy i j with r|r|r
  · exact False.elim (Nat.ne_of_lt (inc i j r) eq)
  · exact r
  · exact False.elim (Nat.ne_of_lt (inc j i r) eq.symm)

theorem rectangle (hs : Sturmian f) {B x w m t : Nat}
    (hd : Dense f B) (h : Rigid f x w m) (hm : m ≤ x)
    (ht : 0 < t) (fit : t*B ≤ m) :
    ∃ vs : List Block, vs.Nodup ∧ vs.length = t*t ∧
      ∀ v ∈ vs, Inside f (x-m) (m+w+m) v := by
  obtain ⟨l,hl,il⟩ := selectors hd (x-m)
  obtain ⟨r,hr,ir⟩ := selectors hd (x+w)
  let u := fun k => l (k/t)
  let v := fun k => r (k%t)
  let z := fun k => block f (u k) (v k-u k)
  have bounds : ∀ k, k < t*t →
      (x-m ≤ u k ∧ u k < x ∧ good f (u k)) ∧
      (x+w ≤ v k ∧ v k < x+w+m ∧ good f (v k)) := by
    intro k hk
    have a := Nat.mul_le_mul_right B (show k/t+1 ≤ t from (Nat.div_lt_iff_lt_mul ht).mpr hk)
    have b := Nat.mul_le_mul_right B (show k%t+1 ≤ t from Nat.mod_lt k ht)
    have c := hl (k/t)
    have d := hr (k%t)
    unfold u v
    exact ⟨⟨by omega,by omega,c.2.2⟩,⟨by omega,by omega,d.2.2⟩⟩
  refine ⟨(List.range (t*t)).map z,enumerate _ _ ?_,by simp,?_⟩
  · intro i j hi hj same
    have a := bounds i hi
    have b := bounds j hj
    have eq := separate hs.1 h (i:=u i) (j:=u j) (l:=v i-u i) (t:=v j-u j)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) same
    have left : i/t = j/t := il eq.1
    have right : i%t = j%t := ir (show v i = v j by omega)
    rw [← Nat.div_add_mod i t,left,right,Nat.div_add_mod]
  · intro b hb
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hb
    have a := bounds k (List.mem_range.mp hk)
    exact ⟨u k,v k-u k,by omega,by omega,square hs.1 hs.2.1 a.1.2.2 a.2.2.2 (by omega),rfl⟩

theorem popular (hs : Sturmian f) {B m n t : Nat} (hd : Dense f B)
    (ht : 0 < t) (fit : t*B ≤ m) (hn : 5*m ≤ n) :
    ∃ vs ws : List Block, vs.Nodup ∧ vs.length = t*t ∧ ws.Nodup ∧ ws.length = m ∧
      ∀ u ∈ ws, ∃ a, u = block f a n ∧ ∀ v ∈ vs, Inside f a n v := by
  obtain ⟨x,hx,h⟩ := anchor hs.1 hs.2.2 m (2*m)
  obtain ⟨vs,hv,sz,ins⟩ := rectangle hs hd h (by omega) ht fit
  let start := fun j => x-2*m+j
  let z := fun j => block f (start j) n
  refine ⟨vs,(List.range m).map z,hv,sz,enumerate _ _ ?_,by simp,?_⟩
  · intro i j hi hj same
    have e := separate hs.1 h (i:=start i) (j:=start j) (l:=n) (t:=n)
      (by unfold start; omega) (by unfold start; omega) (by unfold start; omega) (by unfold start; omega) (by unfold start; omega) (by unfold start; omega) same
    unfold start at e; omega
  · intro u hu
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hu
    have := List.mem_range.mp hj
    refine ⟨start j,rfl,?_⟩
    intro v hv'
    obtain ⟨i,l,a,b,c,d⟩ := ins v hv'
    exact ⟨i,l,by unfold start; omega,by unfold start; omega,c,d⟩

def Bounded (f : Count) :=
  ∃ K : Nat, 0 < K ∧ ∀ x w d, 0 < d → K*d ≤ w → ¬ Per f x w d

theorem uniform (hs : Sturmian f) (bounded : Bounded f) : Rich f := by
  obtain ⟨B,hd⟩ := density hs
  obtain ⟨K,hk,bd⟩ := bounded
  let D := (K+2)*B
  have dp : 0 < D := Nat.mul_pos (by omega) hd.1
  refine ⟨(2*D)*(2*D),D,?_⟩
  intro n hn a
  let t := n/D
  let m := t*B
  have ht : 0 < t := Nat.div_pos hn dp
  have fit : m+K*m+m ≤ n := by
    have : t*D ≤ n := Nat.div_mul_le_self _ _
    unfold D at this
    rw [Nat.mul_left_comm, Nat.add_mul] at this
    unfold m
    omega
  have rigid : Rigid f (a+m) (K*m) m := by
    intro d hd' dm
    exact bd _ _ _ hd' (Nat.mul_le_mul_left K dm)
  obtain ⟨vs,hv,sz,ins⟩ := rectangle hs hd rigid (by omega) ht (Nat.le_refl _)
  rw [Nat.add_sub_cancel] at ins
  refine ⟨vs,hv,?_,?_⟩
  · intro v h
    obtain ⟨i,l,r,s,u,eq⟩ := ins v h
    exact ⟨i,l,r,by omega,u,eq⟩
  · have small : n ≤ 2*D*t := by
      have hi := (Nat.div_lt_iff_lt_mul dp).mp (show n / D < t+1 from Nat.lt_succ_self _)
      rw [Nat.succ_mul,Nat.mul_comm t D] at hi
      rw [Nat.mul_assoc]
      have := Nat.le_mul_of_pos_right D ht
      omega
    rw [sz,Nat.mul_mul_mul_comm (2*D) (2*D) t t]
    exact Nat.mul_le_mul small small

theorem common_family (hs : Sturmian f) :
    ∃ B, 0 < B ∧ ∀ n, 5*B ≤ n →
      ∃ vs ws : List Block, vs.Nodup ∧ vs.length = (n/5/B)*(n/5/B) ∧
        ws.Nodup ∧ ws.length = n/5 ∧
        ∀ u ∈ ws, ∃ a, u = block f a n ∧ ∀ v ∈ vs, Inside f a n v := by
  obtain ⟨B,hd⟩ := density hs
  refine ⟨B,hd.1,?_⟩
  intro n hn
  have h : B ≤ n/5 := by omega
  exact popular hs hd (Nat.div_pos h hd.1) (Nat.div_mul_le_self _ _) (by omega)

-- Read the profile as a literal sequence of letters. The two positions
-- may have different prefix totals before the start of the factor.
def bit (f : Count) (i : Nat) := f (i+1) - f i

theorem extendMass (hf : Binary f) (i t : Nat) :
    mass f i (t+1) = mass f i t + bit f (i+t) := by
  have := mono hf (Nat.le_add_right i t)
  have := (hf.2 (i+t)).1
  unfold mass bit
  rw [← Nat.add_assoc]
  omega

theorem block_iff (hf : Binary f) (i j l : Nat) :
    block f i l = block f j l ↔ ∀ t, t < l → bit f (i+t) = bit f (j+t) := by
  constructor
  · intro eq t lt
    have aux : ∀ k, k ≤ l → mass f i k = mass f j k := by
      intro k hk
      have e := congrArg (fun v : Block => v.2 k) eq
      change mass f i (min k l) = mass f j (min k l) at e
      rwa [Nat.min_eq_left hk] at e
    have h := aux (t+1) lt
    rw [extendMass hf, extendMass hf j, aux t (by omega)] at h
    exact Nat.add_left_cancel h
  · intro letters
    have aux : ∀ k, k ≤ l → mass f i k = mass f j k := by
      intro k
      induction k with
      | zero => simp [mass]
      | succ k ih =>
        intro hk
        rw [extendMass hf, extendMass hf j, ih (by omega), letters k hk]
    unfold block
    congr 1
    funext t
    exact aux _ (Nat.min_le_right t l)

theorem slide (hf : Binary f) (i d : Nat) :
    mass f (i+1) d = mass f i d ↔ bit f i = bit f (i+d) := by
  have a := mono hf (Nat.le_add_right i d)
  have b := mono hf (Nat.le_add_right (i+1) d)
  have c := (hf.2 i).1
  have e := (hf.2 (i+d)).1
  unfold mass bit
  rw [show i+1+d=i+d+1 by omega] at b ⊢
  omega

theorem per_iff (hf : Binary f) (x l d : Nat) :
    Per f x l d ↔ ∀ i, x ≤ i → i+d < x+l → bit f i = bit f (i+d) := by
  constructor
  · intro h i hx hi
    exact (slide hf i d).mp ((h _ (by omega) (by omega)).trans (h i hx (by omega)).symm)
  · intro h i hx
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hx
    clear hx
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih =>
      intro hk
      exact ((slide hf (x+k) d).mpr (h _ (by omega) (by omega))).trans (ih (by omega))

theorem tail_iff (hf : Binary f) :
    EventuallyPeriodic f ↔ ∃ a d, 0 < d ∧ ∀ i, a ≤ i → bit f i = bit f (i+d) := by
  constructor
  · rintro ⟨a,d,b,hd,h⟩
    refine ⟨a,d,hd,?_⟩
    intro i hi
    apply (slide hf i d).mp
    unfold mass
    rw [h _ (by omega),h i hi,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
  · rintro ⟨a,d,hd,h⟩
    refine ⟨a,d,mass f a d,hd,?_⟩
    intro i hi
    have p := (per_iff hf a (i+d) d).mpr (fun k hk _ => h k hk)
    have eq := p i hi (by omega)
    have := mono hf (Nat.le_add_right i d)
    unfold mass at *
    omega

-- A periodic window has at most n*d different nonempty substrings.
-- Reduce one start at a time, not the prefix totals of the entire word.
def Occurs (f : Count) (a n : Nat) (v : Block) :=
  ∃ i l, a ≤ i ∧ 0 < l ∧ i+l ≤ a+n ∧ v = block f i l

theorem rewind (hf : Binary f) {a n d : Nat} (hd : 0 < d)
    (hp : Per f a n d) (l k : Nat) (hi : a+k+l ≤ a+n) :
    ∃ j, j < d ∧ block f (a+k) l = block f (a+j) l := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases small : k < d
    · exact ⟨k,small,rfl⟩
    obtain ⟨j,hj,eq⟩ := ih (k-d) (by omega) (by omega)
    refine ⟨j,hj,Eq.trans ?_ eq⟩
    symm
    apply (block_iff hf _ _ _).mpr
    intro t ht
    have e := (per_iff hf a n d).mp hp (a+(k-d)+t) (by omega) (by omega)
    rwa [show a+(k-d)+t+d = a+k+t by omega] at e

theorem period_cap (hf : Binary f) {a n d : Nat} (hd : 0 < d)
    (hp : Per f a n d) (vs : List Block) (hn : vs.Nodup)
    (hv : ∀ v ∈ vs, Occurs f a n v) : vs.length ≤ n*d := by
  let pool := (List.range n).flatMap fun u =>
    (List.range d).map fun j => block f (a+j) (u+1)
  have size : pool.length = n*d := by
    unfold pool
    rw [List.length_flatMap]
    simp only [List.length_map,List.length_range,List.map_const']
    simp
  rw [← size]
  apply hn.length_le_of_subset
  intro v h
  obtain ⟨i,l,ai,hl,fit,rfl⟩ := hv v h
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ai
  obtain ⟨j,hj,e⟩ := rewind hf hd hp l k fit
  refine List.mem_flatMap.mpr ⟨l-1,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_map.mpr ⟨j,List.mem_range.mpr hj,?_⟩
  rw [Nat.sub_add_cancel hl]
  exact e.symm

theorem defect (hf : Binary f) {a n d : Nat} (hd : 0 < d) (fit : d ≤ n)
    (vs : List Block) (hn : vs.Nodup) (hv : ∀ v ∈ vs, Occurs f a n v)
    (many : n*d < vs.length) (b : Nat) :
    ∃ i, a ≤ i ∧ i+d ≤ a+n ∧ mass f i d ≠ b := by
  apply Classical.byContradiction
  intro no
  have const : ∀ i, a ≤ i → i+d ≤ a+n → mass f i d = b := by
    intro i h g
    exact Classical.byContradiction (fun z => no ⟨i,h,g,z⟩)
  have hp : Per f a n d := fun i h g =>
    (const i h g).trans (const a (Nat.le_refl a) (Nat.add_le_add_left fit a)).symm
  exact Nat.not_le_of_gt many (period_cap hf hd hp vs hn hv)

theorem necessary (hf : Binary f) (hr : Rich f) : Bounded f := by
  obtain ⟨C,N,h⟩ := hr
  let K := C+N+1
  refine ⟨K,by omega,?_⟩
  intro a n d hd long hp
  have hK : K ≤ K*d := Nat.le_mul_of_pos_right _ hd
  obtain ⟨vs,hn,hv,size⟩ := h n (by omega) a
  have occ : ∀ v ∈ vs, Occurs f a n v := by
    intro v mem
    obtain ⟨i,l,hi,fit,⟨u,hu,eq,_⟩,e⟩ := hv v mem
    exact ⟨i,l,hi,by omega,fit,e⟩
  have z := Nat.le_trans size (Nat.mul_le_mul_left C (period_cap hf hd hp vs hn occ))
  rw [Nat.mul_left_comm C] at z
  have sm := Nat.mul_lt_mul_of_pos_right (show C < K by omega) hd
  exact Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_left
    (Nat.lt_of_lt_of_le sm long) (by omega : 0 < n)) z

theorem criterion (hs : Sturmian f) : Rich f ↔ Bounded f :=
  ⟨necessary hs.1, uniform hs⟩

#check question_four
#check common_family
#check defect
#check criterion
#print axioms block_iff
#print axioms per_iff
#print axioms tail_iff
#print axioms preserve
#print axioms stable
#print axioms binary
#print axioms balanced
#print axioms aperiodic
#print axioms witness
#print axioms encode
#print axioms cap
#print axioms notRich
#print axioms question_four
#print axioms square
#print axioms propagate
#print axioms anchor
#print axioms separate
#print axioms density
#print axioms rectangle
#print axioms popular
#print axioms common_family
#print axioms uniform
#print axioms rewind
#print axioms period_cap
#print axioms defect
#print axioms necessary
#print axioms criterion
end Cuts
