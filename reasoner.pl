% Propositional Logic Symbolic Reasoner
% Operators: neg(P), and(P,Q), or(P,Q), imp(P,Q), iff(P,Q)

% --- Evaluation ---

eval(true,  _, true).
eval(false, _, false).
eval(A, Assign, V) :- atom(A), A \= true, A \= false, member(A=V, Assign), !.
eval(neg(P), Assign, true)  :- eval(P, Assign, false).
eval(neg(P), Assign, false) :- eval(P, Assign, true).
eval(and(P,Q), Assign, true)  :- eval(P, Assign, true), eval(Q, Assign, true).
eval(and(P,Q), Assign, false) :- eval(P, Assign, VP), eval(Q, Assign, VQ), (VP = false ; VQ = false), !.
eval(or(P,Q),  Assign, true)  :- eval(P, Assign, VP), eval(Q, Assign, VQ), (VP = true ; VQ = true), !.
eval(or(P,Q),  Assign, false) :- eval(P, Assign, false), eval(Q, Assign, false).
eval(imp(P,Q), Assign, V) :- eval(or(neg(P), Q), Assign, V).
eval(iff(P,Q), Assign, V) :- eval(and(imp(P,Q), imp(Q,P)), Assign, V).

% --- Atoms & Assignments ---

atoms(true,  []).
atoms(false, []).
atoms(A, [A]) :- atom(A), A \= true, A \= false.
atoms(neg(P), As)   :- atoms(P, As).
atoms(and(P,Q), As) :- atoms(P, AP), atoms(Q, AQ), union(AP, AQ, As).
atoms(or(P,Q),  As) :- atoms(P, AP), atoms(Q, AQ), union(AP, AQ, As).
atoms(imp(P,Q), As) :- atoms(P, AP), atoms(Q, AQ), union(AP, AQ, As).
atoms(iff(P,Q), As) :- atoms(P, AP), atoms(Q, AQ), union(AP, AQ, As).

assignments([], []).
assignments([A|As], [A=V|Rest]) :- member(V, [true, false]), assignments(As, Rest).

% --- Tautology / SAT / Equivalence ---

tautology(F) :- atoms(F, As), \+ (assignments(As, Assign), eval(F, Assign, false)).
satisfiable(F) :- atoms(F, As), assignments(As, Assign), eval(F, Assign, true), !.
unsatisfiable(F) :- \+ satisfiable(F).
logically_equivalent(F, G) :- tautology(iff(F, G)).
entails(Assumptions, Conclusion) :-
    foldl([A, Acc, and(Acc,A)]>>true, Assumptions, true, Premise),
    tautology(imp(Premise, Conclusion)).

% --- Inference Rules ---

infer(modus_ponens,  [P, imp(P,Q)],        Q).
infer(modus_tollens, [imp(P,Q), neg(Q)],   neg(P)).
infer(hyp_syllogism, [imp(P,Q), imp(Q,R)], imp(P,R)).
infer(disj_syllogism,[or(P,Q),  neg(P)],   Q).
infer(disj_syllogism,[or(P,Q),  neg(Q)],   P).
infer(simplification,[and(P,_)],           P).
infer(simplification,[and(_,Q)],           Q).
infer(conjunction,   [P, Q],               and(P,Q)).
infer(addition,      [P],                  or(P,_)).
infer(double_neg,    [neg(neg(P))],        P).
infer(absorption,    [imp(P,Q)],           imp(P,and(P,Q))).
infer(demorgan,      [neg(and(P,Q))],      or(neg(P),neg(Q))).
infer(demorgan,      [neg(or(P,Q))],       and(neg(P),neg(Q))).

% --- Forward-Chaining Proof Engine ---

prove(KB, Goal) :- member(Goal, KB), !.
prove(KB, Goal) :- prove_depth(KB, Goal, 6).

prove_depth(KB, Goal, _) :- member(Goal, KB), !.
prove_depth(_, _, 0) :- !, fail.
prove_depth(KB, Goal, Depth) :-
    Depth > 0,
    infer(Rule, Premises, Derived),
    maplist({KB}/[P]>>(member(P, KB)), Premises),
    \+ member(Derived, KB),
    D1 is Depth - 1,
    prove_depth([Derived|KB], Goal, D1),
    format("  [~w] derived: ~w~n", [Rule, Derived]).

% --- NNF / CNF Conversion ---

to_nnf(true,  true).
to_nnf(false, false).
to_nnf(A, A) :- atom(A).
to_nnf(neg(true),  false).
to_nnf(neg(false), true).
to_nnf(neg(neg(P)),    NNF) :- to_nnf(P, NNF).
to_nnf(neg(and(P,Q)),  NNF) :- to_nnf(or(neg(P), neg(Q)), NNF).
to_nnf(neg(or(P,Q)),   NNF) :- to_nnf(and(neg(P), neg(Q)), NNF).
to_nnf(neg(imp(P,Q)),  NNF) :- to_nnf(and(P, neg(Q)), NNF).
to_nnf(neg(iff(P,Q)),  NNF) :- to_nnf(or(and(P,neg(Q)), and(neg(P),Q)), NNF).
to_nnf(imp(P,Q), NNF) :- to_nnf(or(neg(P), Q), NNF).
to_nnf(iff(P,Q), NNF) :- to_nnf(and(imp(P,Q), imp(Q,P)), NNF).
to_nnf(and(P,Q), and(NP,NQ)) :- to_nnf(P,NP), to_nnf(Q,NQ).
to_nnf(or(P,Q),  or(NP,NQ))  :- to_nnf(P,NP), to_nnf(Q,NQ).
to_nnf(neg(A), neg(A)) :- atom(A).

to_cnf(F, CNF) :- to_nnf(F, NNF), distribute(NNF, CNF).

distribute(and(P,Q), and(CP,CQ)) :- distribute(P,CP), distribute(Q,CQ).
distribute(or(P,Q), CNF) :-
    distribute(P, CP), distribute(Q, CQ), dist_or(CP, CQ, CNF).
distribute(F, F). % literal

dist_or(and(P,Q), R, and(C1,C2)) :- dist_or(P,R,C1), dist_or(Q,R,C2).
dist_or(P, and(Q,R), and(C1,C2)) :- dist_or(P,Q,C1), dist_or(P,R,C2).
dist_or(P, Q, or(P,Q)).

% --- Pretty Printing ---

print_formula(true)      :- write('T').
print_formula(false)     :- write('F').
print_formula(A)         :- atom(A), write(A).
print_formula(neg(P))    :- write('~'), print_formula(P).
print_formula(and(P,Q))  :- write('('), print_formula(P), write(' & '),  print_formula(Q), write(')').
print_formula(or(P,Q))   :- write('('), print_formula(P), write(' | '),  print_formula(Q), write(')').
print_formula(imp(P,Q))  :- write('('), print_formula(P), write(' -> '), print_formula(Q), write(')').
print_formula(iff(P,Q))  :- write('('), print_formula(P), write(' <-> '),print_formula(Q), write(')').

print_val(true)  :- write('T').
print_val(false) :- write('F').

print_truth_table(F) :-
    atoms(F, As),
    nl, maplist([A]>>(format("~w  ", [A])), As), write('| Result'), nl,
    length(As, N), Sep is (N * 4) + 12,
    forall(between(1, Sep, _), write('-')), nl,
    forall(
        assignments(As, Assign),
        ( eval(F, Assign, V),
          maplist([A]>>(member(A=AV, Assign), print_val(AV), write('   ')), As),
          write('| '), print_val(V), nl )
    ).

% --- Demo ---

:- initialization(run_demo, main).

run_demo :-
    nl, write('=== 1. Tautologies ==='), nl,
    F1 = or(p, neg(p)),                              % excluded middle
    F2 = imp(and(p, imp(p,q)), q),                   % modus ponens schema
    F3 = iff(neg(and(p,q)), or(neg(p),neg(q))),      % de morgan
    show_tautology(F1), show_tautology(F2), show_tautology(F3),

    nl, write('=== 2. Satisfiability ==='), nl,
    ( satisfiable(and(p,q))        -> write('  and(p,q)    satisfiable')   ; true ), nl,
    ( unsatisfiable(and(p,neg(p))) -> write('  and(p,~p)   unsatisfiable') ; true ), nl,

    nl, write('=== 3. Equivalence ==='), nl,
    show_equiv(imp(p,q),      or(neg(p),q),     'p->q  =  ~p|q'),
    show_equiv(neg(and(p,q)), or(neg(p),neg(q)),'~(p&q)  =  ~p|~q'),

    nl, write('=== 4. Entailment ==='), nl,
    ( entails([p, imp(p,q)], q)            -> write('  {p, p->q}  |=  q')   ; true ), nl,
    ( entails([imp(p,q), neg(q)], neg(p))  -> write('  {p->q, ~q}  |=  ~p') ; true ), nl,

    nl, write('=== 5. Inference ==='), nl,
    infer(modus_ponens,  [rain, imp(rain,wet)],     C1), format('  MP:  ~w~n', [C1]),
    infer(modus_tollens, [imp(rain,wet), neg(wet)], C2), format('  MT:  ~w~n', [C2]),
    infer(hyp_syllogism, [imp(a,b), imp(b,c)],      C3), format('  HS:  ~w~n', [C3]),
    infer(demorgan,      [neg(and(p,q))],           C4), format('  DM:  ~w~n', [C4]),

    nl, write('=== 6. Proof  KB={p, p->q, q->r}  goal=r ==='), nl,
    ( prove([p, imp(p,q), imp(q,r)], r) -> write('  proved: r') ; write('  failed') ), nl,

    nl, write('=== 7. Normal Forms  ~(p -> (q & ~r)) ==='), nl,
    Orig = neg(imp(p, and(q, neg(r)))),
    to_nnf(Orig, NNF), to_cnf(Orig, CNF),
    write('  NNF: '), print_formula(NNF), nl,
    write('  CNF: '), print_formula(CNF), nl,

    nl, write('=== 8. Truth Table  p -> q ==='),
    print_truth_table(imp(p,q)), nl.

show_tautology(F) :-
    ( tautology(F) -> write('  tautology:     ') ; write('  not tautology: ') ),
    print_formula(F), nl.

show_equiv(F, G, Label) :-
    ( logically_equivalent(F,G) -> write('  equivalent:     ') ; write('  not equivalent: ') ),
    write(Label), nl.