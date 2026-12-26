const mango = (name, type, c) => ({
  name,
  type,
  colors: {
    'editor.background': c.background,
    'editor.foreground': c.text,
  },
  tokenColors: [
    {
      scope: ['keyword', 'storage', 'support.type'],
      settings: { foreground: c.keyword },
    },
    {
      scope: ['keyword.operator', 'punctuation'],
      settings: { foreground: c.symbol },
    },
    {
      scope: ['entity', 'variable.function', 'support.function'],
      settings: { foreground: c.name },
    },
    {
      scope: ['constant', 'string'],
      settings: { foreground: c.literal },
    },
    {
      scope: ['comment'],
      settings: { foreground: c.symbol, fontStyle: 'italic' },
    },
  ],
});

export const themes = [
  mango('mango-dark', 'dark', {
    background: '#262015',
    text: '#fbf3df',
    keyword: '#ffb35c',
    name: '#8fdb9f',
    literal: '#ffd468',
    symbol: '#b3a582',
  }),
  mango('mango-light', 'light', {
    background: '#fffbee',
    text: '#1d1a12',
    keyword: '#a84300',
    name: '#24743a',
    literal: '#7d5a00',
    symbol: '#76694a',
  }),
];
